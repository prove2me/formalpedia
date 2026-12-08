-- Prove2me | Definitions.hex_b3.hex_fa.Def_PPSLattice_PublicGarb
-- name    : PPSLattice_PublicGarb
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:41:35.071897+00:00
-- url     : https://prove2.me/theorems/b3fa9e6c-c4b2-590d-b483-376f8016499d
-- title:
--   Blind garbling with public parameters separated from the raw key
-- statement:
--   A garbling interface passes the security parameter, gate budget, and input width explicitly alongside the raw key. The exact runtime and semi-adaptive security experiments retain the mission’s circuit and adversary types.
-- source:
--   WW24, Definition 4.1 and Theorem 4.2, https://opencryptology.org/2024/1486/versions/20260428T172000Z.pdf#page=11. Related mission theorem https://prove2.me/theorems/2bc496c7-4311-5ed6-8c51-03f4475517d8.

import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

/-- Garbling algorithms that receive the public security, gate-budget, and input-width
parameters separately from the cryptographic key. -/
structure PublicGarb where
  setup : ℕ → ℕ → ℕ → PMF Str
  inpGarb : ℕ → ℕ → ℕ → Str → Str → Str
  circGarb : ℕ → ℕ → ℕ → Str → RestrictedDec.Circuit → PMF Str
  eval : Str → Str → Str
  sim : ℕ → ℕ → ℕ → Str → Str → Str → PMF Str
  glen : ℕ → ℕ → ℕ → ℕ → ℕ

namespace PublicGarb

/-- The source interaction keeps the public context outside the raw key. -/
noncomputable def run (G : PublicGarb) (A : RestrictedDec.Adversary) (lam s ell : ℕ)
    (k : Str) (b : Bool) : ℕ → ℕ → Str → Str → Str → PMF Bool
  | 0, _, _, _, _ => PMF.uniformOfFintype Bool
  | fuel + 1, ph, x, st, input =>
    (A.activate lam st input).bind fun r =>
      match decGMove r.2 with
      | .query (some C) =>
        if circSize C ≤ s then
          (G.circGarb lam s ell k C).bind fun Ct => run G A lam s ell k b fuel ph x r.1 Ct
        else run G A lam s ell k b fuel ph x r.1 []
      | .query none => run G A lam s ell k b fuel ph x r.1 []
      | .input x' =>
        if ph = 0 ∧ x'.length = ell then
          run G A lam s ell k b fuel 1 x' r.1 (G.inpGarb lam s ell k x')
        else PMF.uniformOfFintype Bool
      | .circ (some C) =>
        if ph = 1 ∧ circSize C ≤ s then
          (if b then G.sim lam s ell k x (C.eval x) else G.circGarb lam s ell k C).bind fun Ct =>
            run G A lam s ell k b fuel 2 x r.1 Ct
        else PMF.uniformOfFintype Bool
      | .circ none => PMF.uniformOfFintype Bool
      | .guess b' => if ph = 2 then PMF.pure b' else PMF.uniformOfFintype Bool

/-- The source security game chooses the public context from the same initial adversary
message as the mission and samples only the unframed raw key. -/
noncomputable def game (G : PublicGarb) (A : RestrictedDec.Adversary) (lam : ℕ) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun r0 =>
    let fs := BeyondDS.untup r0.2
    let s := BeyondDS.decNat (fs.getD 0 [])
    let ell := BeyondDS.decNat (fs.getD 1 [])
    if 1 ≤ s ∧ 1 ≤ ell then
      (PMF.uniformOfFintype Bool).bind fun b =>
        (G.setup lam s ell).bind fun k =>
          (G.run A lam s ell k b (A.p.eval lam) 0 [] r0.1 (encNat lam)).map
            fun b' => decide (b' = b)
    else PMF.uniformOfFintype Bool

/-- The source contract expresses exact length, supportwise correctness, computational
security in the public-parameter game, and exact blindness for every supported raw key. -/
def IsBlind (G : PublicGarb) : Prop :=
  (∀ lam s ell : ℕ, 1 ≤ lam → 1 ≤ s → 1 ≤ ell → ∀ k ∈ (G.setup lam s ell).support,
      ∀ C : RestrictedDec.Circuit, circSize C ≤ s →
        ∀ Ct ∈ (G.circGarb lam s ell k C).support, Ct.length = G.glen lam s ell C.outs.length) ∧
    (∀ lam s ell : ℕ, 1 ≤ lam → 1 ≤ s → 1 ≤ ell → ∀ k ∈ (G.setup lam s ell).support,
      ∀ C : RestrictedDec.Circuit, circSize C ≤ s → ∀ x : Str, x.length = ell →
        ∀ Ct ∈ (G.circGarb lam s ell k C).support,
          G.eval Ct (G.inpGarb lam s ell k x) = C.eval x) ∧
    (∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam => |((G.game A lam) true).toReal - 1 / 2|) ∧
    (∀ lam s ell : ℕ, 1 ≤ lam → 1 ≤ s → 1 ≤ ell → ∀ k ∈ (G.setup lam s ell).support,
      ∀ C : RestrictedDec.Circuit, circSize C ≤ s → ∀ x : Str, x.length = ell →
        (AvgPHETH.uniformDist C.outs.length).bind (G.sim lam s ell k x) =
          AvgPHETH.uniformDist (G.glen lam s ell C.outs.length))

abbrev Context := ℕ × ℕ × ℕ × Str

/-- Encode the context, raw key, and any remaining inputs in one flat tuple. -/
def argsCode (k : Context) (args : List Str) : Str :=
  BeyondDS.tup (encNat k.1 :: encNat k.2.1 :: encNat k.2.2.1 :: k.2.2.2 :: args)

/-- The source algorithms receive unary public parameters and the raw key as separate
fields. A single machine is required for each operation over all parameter values. -/
def Efficient (G : PublicGarb) : Prop :=
  PPTSampler (fun a : ℕ × ℕ × ℕ => BeyondDS.tup [encNat a.1, encNat a.2.1, encNat a.2.2])
      (fun a => G.setup a.1 a.2.1 a.2.2) ∧
    PolyTimeOn (fun a : Context × Str => argsCode a.1 [a.2])
      (fun a => G.inpGarb a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) ∧
    PPTSampler (fun a : Context × RestrictedDec.Circuit => argsCode a.1 [a.2.code])
      (fun a => G.circGarb a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) ∧
    PolyTimeOn (fun a : Str × Str => BeyondDS.tup [a.1, a.2]) (fun a => G.eval a.1 a.2) ∧
    PPTSampler (fun a : Context × Str × Str => argsCode a.1 [a.2.1, a.2.2])
      (fun a => G.sim a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2)

end PublicGarb
end PPSLattice


