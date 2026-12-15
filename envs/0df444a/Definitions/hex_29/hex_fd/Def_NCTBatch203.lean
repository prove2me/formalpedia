-- Prove2me | Definitions.hex_29.hex_fd.Def_NCTBatch203
-- name    : NCTBatch203
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:46:30.842481+00:00
-- url     : https://prove2.me/theorems/29fd9a46-f91a-5d40-ae9b-2c52c31876fa
-- title:
--   The decoded strategy of answer reduction
-- statement:
--   The extracted measurements determine a strategy for the longer answers. The argument compares its score with that of the reduced strategy, using the specification of the programs that sample the proof queries.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/SoundExtract.lean
--   Companion modules in the same revision include MIPRE.Background.AnswerReduction.SoundDecoded, MIPRE.Background.AnswerReduction.StageProg, MIPRE.Background.Tailored.AnswerReduction.SoundSetup.

import Definitions.hex_95.hex_47.Def_NCTBatch200
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_dc.hex_30.Def_NCTBatch191
import Definitions.hex_02.hex_4b.Def_NCTBatch182
import Definitions.hex_fc.hex_da.Def_NCTBatch121
import Definitions.hex_c3.hex_9b.Def_NCTBatch194

/- MIPRE.Background.AnswerReduction.SoundDecoded -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Soundness of answer reduction: the decoded strategy

Piece AR-5e of `planning/answer-reduction.md` (`lem:ar-ora`): a strategy for the typed
oracularized game of the input verifier, on the typed strategy's state. An oracle measures the
extracted simultaneous measurement `J` and answers the pair decoded from the first two answer
polynomials its outcome carries on their blocks (`decO`); an isolated player measures the
extracted `G` of its own copy and answers the decoded polynomial (`decV`). The decoder `dec` is a
parameter here.

Each of the nine ordered pairs of roles fails at most (`condFail_OO_le`, `condFail_Ov_le`, ...):

* the game check of an oracle's decoded pair, which fails only if `J`'s outcome is not placed on
  its blocks or the PCP check rejects it at at least half the points (the hypothesis `hgc`, the
  contrapositive of the PCP's soundness): `gcA_le`;
* the disagreement of the decoded answers, which is at most that of the polynomials.

The failure of the decoded strategy is then at most a constant times the errors of
`SoundRelations`, `SoundPoly` and `SoundGameCheck` (`one_sub_povmValue_decoded_le`).

The decoded measurements are coarse-grainings of the extracted projective ones, so the decoded
strategy is a projective strategy in the same model (`decoded`), and no dilation is needed: its
value is at most `ω` of the typed oracularized game in every value model `ω` that dominates the
model (`ValueModel.Dominates`), and oracularization's soundness in `ω` bounds the input verifier
(`val_ge_decoded`). The matrix proof dilated a POVM strategy here (Naimark); that step is gone.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.LIDT SAT Pcp
open scoped ComplexOrder

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k)
  [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')
  (check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) →
    Bool) (B : ℕ) (T : M.ProjStrat (typedGame V n P hk S S' check B)) (hL : LIDT.Simul.SoundIn M)
  (B' : ℕ)
  (dec : MvPolynomial (Fin P.m) (Fq P hk) → Verifier.Answers B')

/-! ## The decoding -/

/-- The answer polynomial of copy `i` an outcome of `J` carries: its `i`-th component read on
copy `i`'s block. -/
def gPoly (i : Fin 5) (f : Poly6 P hk) : MvPolynomial (Fin P.m) (Fq P hk) :=
  ((f (blk P i)).blockPoly (blockEmb (P := P) i)).toMv

/-- **An oracle's decoded answer**: the pair decoded from the first two answer polynomials. -/
def decO (f : Poly6 P hk) : OAns (Verifier.Answers B') :=
  .pair (dec (gPoly P hk 0 f)) (dec (gPoly P hk 1 f))

/-- **An isolated player's decoded answer.** -/
def decV (g : Poly1 P hk) : OAns (Verifier.Answers B') :=
  .single (dec (g 0).toMv)

/-- An outcome of `J` is **placed on its blocks** when each of its first five components is the
placement of its reading on its block. -/
def BlockLocal (f : Poly6 P hk) : Prop :=
  ∀ i : Fin 5, f (blk P i) = liftBlk P hk i ((f (blk P i)).blockPoly (blockEmb (P := P) i))

/-- The component of an oracle's answer an isolated player's role checks. -/
def comp {A : Type*} : Role → OAns A → A
  | .bob, .pair _ b => b
  | _, .pair a _ => a
  | _, .single a => a

/-- The answer of an isolated player. -/
def sgl {A : Type*} : OAns A → A
  | .pair a _ => a
  | .single a => a

/-- The typed oracularized game of the input verifier at index `n`, answers of length `B'`. -/
abbrev oGame := CL.Detyping.typedGame roleGraph roleGraph_nonempty
  (fun _ => roleFamily (V.sampler.cl n)) (V.seeded n B').oaccepts

/-- **Alice's decoded measurements.** -/
def MAo : CL.Detyping.Question Role (Fin (V.sampler.dim n)) → POVMIn (OAns (Verifier.Answers B')) 𝒜
  | (.oracle, y) => (JA V n P hk S S' check B T hL y).map (decO P hk B' dec)
  | (.alice, y) => (GA1 V n P hk S S' check B T hL (roleOf 0) 0 y).map (decV P hk B' dec)
  | (.bob, y) => (GA1 V n P hk S S' check B T hL (roleOf 1) 1 y).map (decV P hk B' dec)

/-- **Bob's decoded measurements.** -/
def MBo : CL.Detyping.Question Role (Fin (V.sampler.dim n)) → POVMIn (OAns (Verifier.Answers B')) ℬ
  | (.oracle, y) => (JB V n P hk S S' check B T hL y).map (decO P hk B' dec)
  | (.alice, y) => (GB1 V n P hk S S' check B T hL (roleOf 0) 0 y).map (decV P hk B' dec)
  | (.bob, y) => (GB1 V n P hk S S' check B T hL (roleOf 1) 1 y).map (decV P hk B' dec)

/-- **Alice's decoded measurements are projective**: coarse-grainings of the extracted
projective measurements. -/
theorem MAo_proj :
    ∀ q, IsPVMIn (MAo V n P hk S S' check B T hL B' dec q).op
  | (.oracle, y) => POVMIn.isPVMIn_map (ext6_proj V n P hk S S' check B T hL y).1 _
  | (.alice, y) => POVMIn.isPVMIn_map (ext1_proj V n P hk S S' check B T hL (roleOf 0) 0 y).1 _
  | (.bob, y) => POVMIn.isPVMIn_map (ext1_proj V n P hk S S' check B T hL (roleOf 1) 1 y).1 _

/-- **Bob's decoded measurements are projective.** -/
theorem MBo_proj :
    ∀ q, IsPVMIn (MBo V n P hk S S' check B T hL B' dec q).op
  | (.oracle, y) => POVMIn.isPVMIn_map (ext6_proj V n P hk S S' check B T hL y).2 _
  | (.alice, y) => POVMIn.isPVMIn_map (ext1_proj V n P hk S S' check B T hL (roleOf 0) 0 y).2 _
  | (.bob, y) => POVMIn.isPVMIn_map (ext1_proj V n P hk S S' check B T hL (roleOf 1) 1 y).2 _

/-- **The decoded strategy**: a projective strategy in the model, on the typed strategy's state,
for the typed oracularized game of the input verifier. -/
def decoded : M.ProjStrat (oGame V n B') where
  PA := MAo V n P hk S S' check B T hL B' dec
  PB := MBo V n P hk S S' check B T hL B' dec
  projA := MAo_proj V n P hk S S' check B T hL B' dec
  projB := MBo_proj V n P hk S S' check B T hL B' dec
  ψ_unit := T.ψ_unit

/-- The weight of Alice's `J` outcomes whose decoded pair fails the game check. -/
def gcA (y : Fin (V.sampler.dim n) → 𝔽₂) : ℝ :=
  ∑ f, (if (V.seeded n B').gameCheck (.oracle, y) (decO P hk B' dec f) = true then 0 else
    M.bornProb ((JA V n P hk S S' check B T hL y).op f) 1)

/-- The weight of Bob's `J` outcomes whose decoded pair fails the game check. -/
def gcB (y : Fin (V.sampler.dim n) → 𝔽₂) : ℝ :=
  ∑ f, (if (V.seeded n B').gameCheck (.oracle, y) (decO P hk B' dec f) = true then 0 else
    M.bornProb 1 ((JB V n P hk S S' check B T hL y).op f))

/-! ## The nine pairs of roles -/

omit [NeZero P.m] in
variable (M) in
theorem dis_map_decO_le (Mj : POVMIn (Poly6 P hk) 𝒜) (Nj : POVMIn (Poly6 P hk) ℬ) :
    M.dis ((Mj.map (decO P hk B' dec)).map id) ((Nj.map (decO P hk B' dec)).map id)
      ≤ M.dis Mj Nj := by
  rw [POVMIn.map_map, POVMIn.map_map]
  exact M.dis_map_le Mj Nj _

/-- **Two oracles**: the two game checks and the disagreement of the two `J`. -/
theorem condFail_OO_le (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec) (.oracle, y) (.oracle, y)
      ≤ gcA V n P hk S S' check B T hL B' dec y + gcB V n P hk S S' check B T hL B' dec y
        + M.dis (JA V n P hk S S' check B T hL y)
          (JB V n P hk S S' check B T hL y) := by
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit (x := (.oracle, y)) (y := (.oracle, y))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬(SeededGame.shapeOk .oracle a = true ∧
      (V.seeded n B').gameCheck (.oracle, y) a = true))
    (fun b => ¬(SeededGame.shapeOk .oracle b = true ∧
      (V.seeded n B').gameCheck (.oracle, y) b = true)) id id (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        subst hab
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer])
  refine h.trans (add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) ?_)
  · simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · exact dis_map_decO_le M P hk B' dec _ _

omit [NeZero P.m] in
variable (M) in
/-- The decoded answer an oracle's `v`-th component and an isolated player's answer agree
whenever the polynomials agree, as placed polynomials. -/
theorem dis_decO_decV_le (i : Fin 5) (v : Role)
    (hv : ∀ f, comp v (decO P hk B' dec f) = dec (gPoly P hk i f)) (Mj : POVMIn (Poly6 P hk) 𝒜)
    (N : POVMIn (Poly1 P hk) ℬ) :
    M.dis ((Mj.map (decO P hk B' dec)).map (comp v)) ((N.map (decV P hk B' dec)).map sgl)
      ≤ M.dis (Mj.map fun f => f (blk P i)) (N.map fun g => liftBlk P hk i (g 0)) := by
  set h : LowIndDegPoly (F := Fq P hk) (m := P.m') (d := dPcp) → Verifier.Answers B' :=
    fun F => dec ((F.blockPoly (blockEmb (P := P) i)).toMv)
  have e1 : (fun f => comp v (decO P hk B' dec f)) = fun f => h (f (blk P i)) :=
    funext fun f => hv f
  have e2 : (fun g => sgl (decV P hk B' dec g)) = fun g => h (liftBlk P hk i (g 0)) :=
    funext fun g => by
      simp only [sgl, decV, h, liftBlk, LowIndDegPoly.blockPoly_liftIdx (blockEmb_injective i)]
  rw [POVMIn.map_map, POVMIn.map_map, e1, e2, ← POVMIn.map_map Mj (fun f => f (blk P i)) h,
    ← POVMIn.map_map N (fun g => liftBlk P hk i (g 0)) h]
  exact M.dis_map_le _ _ h

omit [NeZero P.m] in
variable (M) in
/-- The mirror image. -/
theorem dis_decV_decO_le (i : Fin 5) (v : Role)
    (hv : ∀ f, comp v (decO P hk B' dec f) = dec (gPoly P hk i f)) (N : POVMIn (Poly1 P hk) 𝒜)
    (Mj : POVMIn (Poly6 P hk) ℬ) :
    M.dis ((N.map (decV P hk B' dec)).map sgl) ((Mj.map (decO P hk B' dec)).map (comp v))
      ≤ M.dis (N.map fun g => liftBlk P hk i (g 0)) (Mj.map fun f => f (blk P i)) := by
  set h : LowIndDegPoly (F := Fq P hk) (m := P.m') (d := dPcp) → Verifier.Answers B' :=
    fun F => dec ((F.blockPoly (blockEmb (P := P) i)).toMv)
  have e1 : (fun f => comp v (decO P hk B' dec f)) = fun f => h (f (blk P i)) :=
    funext fun f => hv f
  have e2 : (fun g => sgl (decV P hk B' dec g)) = fun g => h (liftBlk P hk i (g 0)) :=
    funext fun g => by
      simp only [sgl, decV, h, liftBlk, LowIndDegPoly.blockPoly_liftIdx (blockEmb_injective i)]
  rw [POVMIn.map_map, POVMIn.map_map, e1, e2, ← POVMIn.map_map Mj (fun f => f (blk P i)) h,
    ← POVMIn.map_map N (fun g => liftBlk P hk i (g 0)) h]
  exact M.dis_map_le _ _ h

omit [NeZero P.m] in
variable (M) in
theorem dis_map_const {A : Type*} [Fintype A] (hψ : ‖M.ψ‖ = 1) (Mj : POVMIn A 𝒜) (N : POVMIn A ℬ) :
    M.dis (Mj.map fun _ => ()) (N.map fun _ => ()) = 0 := by
  rw [M.dis_map_eq_sum hψ]
  simp

/-- **An oracle and Alice**: the oracle's game check and the disagreement of its first answer
polynomial with Alice's. -/
theorem condFail_Oa_le (x : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec)
        (.oracle, (roleFamily (V.sampler.cl n) .oracle).eval x)
        (.alice, (roleFamily (V.sampler.cl n) .alice).eval x)
      ≤ gcA V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval x)
        + disPolyA V n P hk S S' check B T hL 0 x := by
  set yO := (roleFamily (V.sampler.cl n) .oracle).eval x
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit (x := (.oracle, yO))
    (y := (.alice, (roleFamily (V.sampler.cl n) .alice).eval x))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬(SeededGame.shapeOk .oracle a = true ∧
      (V.seeded n B').gameCheck (.oracle, yO) a = true))
    (fun b => ¬SeededGame.shapeOk .alice b = true) (comp .alice) sgl (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
            SeededGame.gameCheck, comp, sgl])
  refine h.trans ?_
  have hB : ∑ b, (if ¬SeededGame.shapeOk .alice b = true then M.bornProb 1
      ((MBo V n P hk S S' check B T hL B' dec
        (.alice, (roleFamily (V.sampler.cl n) .alice).eval x)).op b) else 0) = 0 := by
    simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    simp [decV, SeededGame.shapeOk]
  rw [hB, add_zero]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · exact dis_decO_decV_le M P hk B' dec 0 .alice (fun f => rfl) _ _

/-- **An oracle and Bob.** -/
theorem condFail_Ob_le (x : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec)
        (.oracle, (roleFamily (V.sampler.cl n) .oracle).eval x)
        (.bob, (roleFamily (V.sampler.cl n) .bob).eval x)
      ≤ gcA V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval x)
        + disPolyA V n P hk S S' check B T hL 1 x := by
  set yO := (roleFamily (V.sampler.cl n) .oracle).eval x
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit (x := (.oracle, yO))
    (y := (.bob, (roleFamily (V.sampler.cl n) .bob).eval x))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬(SeededGame.shapeOk .oracle a = true ∧
      (V.seeded n B').gameCheck (.oracle, yO) a = true))
    (fun b => ¬SeededGame.shapeOk .bob b = true) (comp .bob) sgl (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
            SeededGame.gameCheck, comp, sgl])
  refine h.trans ?_
  have hB : ∑ b, (if ¬SeededGame.shapeOk .bob b = true then M.bornProb 1
      ((MBo V n P hk S S' check B T hL B' dec
        (.bob, (roleFamily (V.sampler.cl n) .bob).eval x)).op b) else 0) = 0 := by
    simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    simp [decV, SeededGame.shapeOk]
  rw [hB, add_zero]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · exact dis_decO_decV_le M P hk B' dec 1 .bob (fun f => rfl) _ _

/-- **Alice and an oracle.** -/
theorem condFail_aO_le (x : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec)
        (.alice, (roleFamily (V.sampler.cl n) .alice).eval x)
        (.oracle, (roleFamily (V.sampler.cl n) .oracle).eval x)
      ≤ gcB V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval x)
        + disPolyB V n P hk S S' check B T hL 0 x := by
  set yO := (roleFamily (V.sampler.cl n) .oracle).eval x
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit
    (x := (.alice, (roleFamily (V.sampler.cl n) .alice).eval x)) (y := (.oracle, yO))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬SeededGame.shapeOk .alice a = true)
    (fun b => ¬(SeededGame.shapeOk .oracle b = true ∧
      (V.seeded n B').gameCheck (.oracle, yO) b = true)) sgl (comp .alice) (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
            SeededGame.gameCheck, comp, sgl])
  refine h.trans ?_
  have hA : ∑ a, (if ¬SeededGame.shapeOk .alice a = true then M.bornProb
      ((MAo V n P hk S S' check B T hL B' dec
        (.alice, (roleFamily (V.sampler.cl n) .alice).eval x)).op a) 1 else 0) = 0 := by
    simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    simp [decV, SeededGame.shapeOk]
  rw [hA, zero_add]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · exact dis_decV_decO_le M P hk B' dec 0 .alice (fun f => rfl) _ _

/-- **Bob and an oracle.** -/
theorem condFail_bO_le (x : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec)
        (.bob, (roleFamily (V.sampler.cl n) .bob).eval x)
        (.oracle, (roleFamily (V.sampler.cl n) .oracle).eval x)
      ≤ gcB V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval x)
        + disPolyB V n P hk S S' check B T hL 1 x := by
  set yO := (roleFamily (V.sampler.cl n) .oracle).eval x
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit
    (x := (.bob, (roleFamily (V.sampler.cl n) .bob).eval x)) (y := (.oracle, yO))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬SeededGame.shapeOk .bob a = true)
    (fun b => ¬(SeededGame.shapeOk .oracle b = true ∧
      (V.seeded n B').gameCheck (.oracle, yO) b = true)) sgl (comp .bob) (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
            SeededGame.gameCheck, comp, sgl])
  refine h.trans ?_
  have hA : ∑ a, (if ¬SeededGame.shapeOk .bob a = true then M.bornProb
      ((MAo V n P hk S S' check B T hL B' dec
        (.bob, (roleFamily (V.sampler.cl n) .bob).eval x)).op a) 1 else 0) = 0 := by
    simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    simp [decV, SeededGame.shapeOk]
  rw [hA, zero_add]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · exact dis_decV_decO_le M P hk B' dec 1 .bob (fun f => rfl) _ _

/-- **Alice and Alice**: the disagreement of the two extracted polynomial measurements. -/
theorem condFail_aa_le (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec) (.alice, y) (.alice, y)
      ≤ M.dis (GA1 V n P hk S S' check B T hL (roleOf 0) 0 y)
          (GB1 V n P hk S S' check B T hL (roleOf 0) 0 y) := by
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit (x := (.alice, y)) (y := (.alice, y))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬SeededGame.shapeOk .alice a = true) (fun b => ¬SeededGame.shapeOk .alice b = true)
    id id (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        subst hab
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
            SeededGame.gameCheck])
  refine h.trans ?_
  have hA : ∑ a, (if ¬SeededGame.shapeOk .alice a = true then
      M.bornProb ((MAo V n P hk S S' check B T hL B' dec (.alice, y)).op a) 1 else 0) = 0 := by
    simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    simp [decV, SeededGame.shapeOk]
  have hB : ∑ b, (if ¬SeededGame.shapeOk .alice b = true then
      M.bornProb 1 ((MBo V n P hk S S' check B T hL B' dec (.alice, y)).op b) else 0) = 0 := by
    simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    simp [decV, SeededGame.shapeOk]
  rw [hA, hB, zero_add, zero_add]
  simp only [MAo, MBo]
  rw [POVMIn.map_map, POVMIn.map_map]
  exact M.dis_map_le _ _ _

/-- **Alice and Bob** never fail: only the formats are checked. -/
theorem condFail_ab_le (y y' : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec) (.alice, y) (.bob, y') ≤ 0 := by
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit (x := (.alice, y)) (y := (.bob, y'))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬SeededGame.shapeOk .alice a = true) (fun b => ¬SeededGame.shapeOk .bob b = true)
    (fun _ => ()) (fun _ => ()) (fun a b ha hb _ => by
        simp only [not_not] at ha hb
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
            SeededGame.gameCheck])
  refine h.trans (le_of_eq ?_)
  have hA : ∑ a, (if ¬SeededGame.shapeOk .alice a = true then
      M.bornProb ((MAo V n P hk S S' check B T hL B' dec (.alice, y)).op a) 1 else 0) = 0 := by
    simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    simp [decV, SeededGame.shapeOk]
  have hB : ∑ b, (if ¬SeededGame.shapeOk .bob b = true then
      M.bornProb 1 ((MBo V n P hk S S' check B T hL B' dec (.bob, y')).op b) else 0) = 0 := by
    simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    simp [decV, SeededGame.shapeOk]
  rw [hA, hB, dis_map_const M T.ψ_unit]
  norm_num

/-- **Bob and Bob**: the disagreement of the two extracted polynomial measurements. -/
theorem condFail_bb_le (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec) (.bob, y) (.bob, y)
      ≤ M.dis (GA1 V n P hk S S' check B T hL (roleOf 1) 1 y)
          (GB1 V n P hk S S' check B T hL (roleOf 1) 1 y) := by
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit (x := (.bob, y)) (y := (.bob, y))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬SeededGame.shapeOk .bob a = true) (fun b => ¬SeededGame.shapeOk .bob b = true)
    id id (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        subst hab
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
            SeededGame.gameCheck])
  refine h.trans ?_
  have hA : ∑ a, (if ¬SeededGame.shapeOk .bob a = true then
      M.bornProb ((MAo V n P hk S S' check B T hL B' dec (.bob, y)).op a) 1 else 0) = 0 := by
    simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    simp [decV, SeededGame.shapeOk]
  have hB : ∑ b, (if ¬SeededGame.shapeOk .bob b = true then
      M.bornProb 1 ((MBo V n P hk S S' check B T hL B' dec (.bob, y)).op b) else 0) = 0 := by
    simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    simp [decV, SeededGame.shapeOk]
  rw [hA, hB, zero_add, zero_add]
  simp only [MAo, MBo]
  rw [POVMIn.map_map, POVMIn.map_map]
  exact M.dis_map_le _ _ _

/-- **Bob and Alice** never fail: only the formats are checked. -/
theorem condFail_ba_le (y y' : Fin (V.sampler.dim n) → 𝔽₂) :
    M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec) (.bob, y) (.alice, y') ≤ 0 := by
  have h := M.condFail_le_of (G := oGame V n B') T.ψ_unit (x := (.bob, y)) (y := (.alice, y'))
    (MA := MAo V n P hk S S' check B T hL B' dec) (MB := MBo V n P hk S S' check B T hL B' dec)
    (fun a => ¬SeededGame.shapeOk .bob a = true) (fun b => ¬SeededGame.shapeOk .alice b = true)
    (fun _ => ()) (fun _ => ()) (fun a b ha hb _ => by
        simp only [not_not] at ha hb
        show (V.seeded n B').oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
            SeededGame.gameCheck])
  refine h.trans (le_of_eq ?_)
  have hA : ∑ a, (if ¬SeededGame.shapeOk .bob a = true then
      M.bornProb ((MAo V n P hk S S' check B T hL B' dec (.bob, y)).op a) 1 else 0) = 0 := by
    simp only [MAo]
    rw [M.sum_ite_bornProb_one_map]
    simp [decV, SeededGame.shapeOk]
  have hB : ∑ b, (if ¬SeededGame.shapeOk .alice b = true then
      M.bornProb 1 ((MBo V n P hk S S' check B T hL B' dec (.alice, y')).op b) else 0) = 0 := by
    simp only [MBo]
    rw [M.sum_ite_bornProb_one_map']
    simp [decV, SeededGame.shapeOk]
  rw [hA, hB, dis_map_const M T.ψ_unit]
  norm_num

/-! ## The game check -/

/-- **The PCP's soundness, as the decoded strategy needs it**: an outcome of `J` placed on its
blocks, whose evaluations the check accepts at more than half the points, decodes to a pair the
input's game check accepts. -/
def PcpSound : Prop :=
  ∀ (y : Fin (V.sampler.dim n) → 𝔽₂) (f : Poly6 P hk), BlockLocal P hk f →
    Fintype.card (Fin P.m' → Fq P hk) <
      2 * (univ.filter fun z => check y z (fun j => (f j).eval z) = true).card →
    (V.seeded n B').gameCheck (.oracle, y) (decO P hk B' dec f) = true

/-- The fraction of points at which the check rejects an outcome's evaluations. -/
def rejFrac (y : Fin (V.sampler.dim n) → 𝔽₂) (f : Poly6 P hk) : ℝ :=
  ∑ z, uniform (Fin P.m' → Fq P hk) z *
    (if Rej V n P hk check y z (fun j => (f j).eval z) then 1 else 0)

omit [NeZero P.m] in
theorem rejFrac_nonneg (y : Fin (V.sampler.dim n) → 𝔽₂) (f : Poly6 P hk) :
    0 ≤ rejFrac V n P hk check y f :=
  Finset.sum_nonneg fun z _ => mul_nonneg (by simp [uniform]) (by split_ifs <;> norm_num)

omit [NeZero P.m] in
/-- **A placed outcome whose decoded pair fails the game check is rejected at at least half the
points.** -/
theorem one_le_two_mul_rejFrac (hgc : PcpSound V n P hk check B' dec)
    (y : Fin (V.sampler.dim n) → 𝔽₂) (f : Poly6 P hk) (hbl : BlockLocal P hk f)
    (hg : ¬ (V.seeded n B').gameCheck (.oracle, y) (decO P hk B' dec f) = true) :
    1 ≤ 2 * rejFrac V n P hk check y f := by
  have hn : ¬ (Fintype.card (Fin P.m' → Fq P hk) <
      2 * (univ.filter fun z => check y z (fun j => (f j).eval z) = true).card) :=
    fun h => hg (hgc y f hbl h)
  push Not at hn
  have hsplit := Finset.card_filter_add_card_filter_not (s := univ)
    (fun z : Fin P.m' → Fq P hk => check y z (fun j => (f j).eval z) = true)
  have hN : (0 : ℝ) < Fintype.card (Fin P.m' → Fq P hk) := by positivity
  have hcongr : (univ.filter fun z : Fin P.m' → Fq P hk =>
      ¬ check y z (fun j => (f j).eval z) = true)
      = univ.filter fun z => Rej V n P hk check y z (fun j => (f j).eval z) :=
    Finset.filter_congr fun z _ => by simp [Rej]
  rw [hcongr, Finset.card_univ] at hsplit
  have hrej : rejFrac V n P hk check y f
      = ((univ.filter fun z => Rej V n P hk check y z (fun j => (f j).eval z)).card : ℝ)
        / Fintype.card (Fin P.m' → Fq P hk) := by
    simp only [rejFrac, uniform, ← Finset.mul_sum]
    rw [Finset.sum_boole, inv_mul_eq_div]
  rw [hrej, mul_div_assoc', le_div_iff₀ hN, one_mul]
  have : (Fintype.card (Fin P.m' → Fq P hk) : ℝ) ≤
      2 * ((univ.filter fun z => Rej V n P hk check y z (fun j => (f j).eval z)).card : ℝ) := by
    exact_mod_cast (by omega : Fintype.card (Fin P.m' → Fq P hk) ≤
      2 * (univ.filter fun z => Rej V n P hk check y z (fun j => (f j).eval z)).card)
  exact this

omit [NeZero P.m] in
/-- An outcome not placed on block `i` differs from every placed polynomial. -/
theorem ne_liftBlk_of_not {i : Fin 5} {f : Poly6 P hk}
    (h : ¬ f (blk P i) = liftBlk P hk i ((f (blk P i)).blockPoly (blockEmb (P := P) i)))
    (g : LowIndDegPoly (F := Fq P hk) (m := P.m) (d := dPcp)) : f (blk P i) ≠ liftBlk P hk i g := by
  intro hfg
  apply h
  rw [hfg]
  simp only [liftBlk, LowIndDegPoly.blockPoly_liftIdx (blockEmb_injective i)]

/-- **The oracle's game check under Alice's `J`**: the outcomes not placed on their blocks, which
disagree with Bob's placed `G`, plus twice the weight of the rejected evaluations. -/
theorem gcA_le (hgc : PcpSound V n P hk check B' dec) (x : Fin (V.sampler.dim n) → 𝔽₂) :
    gcA V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval x)
      ≤ ∑ i : Fin 5, disPolyA V n P hk S S' check B T hL i x
        + 2 * gcEvA V n P hk S S' check B T hL x := by
  set y := (roleFamily (V.sampler.cl n) .oracle).eval x
  set Mj := JA V n P hk S S' check B T hL y
  set β : Poly6 P hk → ℝ := fun f => M.bornProb (Mj.op f) 1
  have hβ0 : ∀ f, 0 ≤ β f := fun f => M.bornProb_nonneg (Mj.op_nonneg f) zero_le_one
  -- the placed-block failures
  have hdis : ∀ i : Fin 5, ∑ f, (if f (blk P i) = liftBlk P hk i
        ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
      ≤ disPolyA V n P hk S S' check B T hL i x := by
    intro i
    set N := GB1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)
    have hd : disPolyA V n P hk S S' check B T hL i x
        = ∑ f, ∑ g, (if f (blk P i) = liftBlk P hk i (g 0) then 0 else 1)
          * M.bornProb (Mj.op f) (N.op g) :=
      M.dis_map_eq_sum T.ψ_unit Mj N _ _
    rw [hd]
    refine Finset.sum_le_sum fun f _ => ?_
    split_ifs with hbl
    · exact Finset.sum_nonneg fun g _ => mul_nonneg (by split_ifs <;> norm_num)
        (M.bornProb_nonneg (Mj.op_nonneg f) (N.op_nonneg g))
    · simp only [β]
      rw [M.bornProb_one_right _ N]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [if_neg (ne_liftBlk_of_not P hk hbl (g 0)), one_mul]
  -- the rejected evaluations
  have hev : gcEvA V n P hk S S' check B T hL x = ∑ f, rejFrac V n P hk check y f * β f := by
    simp only [gcEvA, rejFrac, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [β, Mj, y]
    split_ifs <;> ring
  -- pointwise
  have hpt : ∀ f, (if (V.seeded n B').gameCheck (.oracle, y) (decO P hk B' dec f) = true then 0
        else β f)
      ≤ ∑ i : Fin 5, (if f (blk P i) = liftBlk P hk i
          ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
        + 2 * (rejFrac V n P hk check y f * β f) := by
    intro f
    have hsum0 : 0 ≤ ∑ i : Fin 5, (if f (blk P i) = liftBlk P hk i
        ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hβ0 f]
    have hr0 := mul_nonneg (rejFrac_nonneg V n P hk check y f) (hβ0 f)
    split_ifs with hg
    · linarith
    · by_cases hbl : BlockLocal P hk f
      · have h1 := one_le_two_mul_rejFrac V n P hk check B' dec hgc y f hbl hg
        nlinarith [hβ0 f]
      · simp only [BlockLocal, not_forall] at hbl
        obtain ⟨i, hi⟩ := hbl
        have hle : (if f (blk P i) = liftBlk P hk i
            ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
            ≤ ∑ i : Fin 5, (if f (blk P i) = liftBlk P hk i
              ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f) :=
          Finset.single_le_sum (f := fun i => if f (blk P i) = liftBlk P hk i
              ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
            (fun i _ => by split_ifs <;> simp [hβ0 f]) (Finset.mem_univ i)
        rw [if_neg hi] at hle
        linarith
  calc gcA V n P hk S S' check B T hL B' dec y
      ≤ ∑ f, (∑ i : Fin 5, (if f (blk P i) = liftBlk P hk i
          ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
        + 2 * (rejFrac V n P hk check y f * β f)) := Finset.sum_le_sum fun f _ => hpt f
    _ = ∑ i : Fin 5, ∑ f, (if f (blk P i) = liftBlk P hk i
          ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
        + 2 * gcEvA V n P hk S S' check B T hL x := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, hev, Finset.mul_sum]
    _ ≤ _ := by
        have := Finset.sum_le_sum fun i (_ : i ∈ univ) => hdis i
        linarith

/-- **The oracle's game check under Bob's `J`**, the mirror image. -/
theorem gcB_le (hgc : PcpSound V n P hk check B' dec) (x : Fin (V.sampler.dim n) → 𝔽₂) :
    gcB V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval x)
      ≤ ∑ i : Fin 5, disPolyB V n P hk S S' check B T hL i x
        + 2 * gcEvB V n P hk S S' check B T hL x := by
  set y := (roleFamily (V.sampler.cl n) .oracle).eval x
  set Mj := JB V n P hk S S' check B T hL y
  set β : Poly6 P hk → ℝ := fun f => M.bornProb 1 (Mj.op f)
  have hβ0 : ∀ f, 0 ≤ β f := fun f => M.bornProb_nonneg zero_le_one (Mj.op_nonneg f)
  have hdis : ∀ i : Fin 5, ∑ f, (if f (blk P i) = liftBlk P hk i
        ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
      ≤ disPolyB V n P hk S S' check B T hL i x := by
    intro i
    set N := GA1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)
    have hd : disPolyB V n P hk S S' check B T hL i x
        = ∑ g, ∑ f, (if liftBlk P hk i (g 0) = f (blk P i) then 0 else 1)
          * M.bornProb (N.op g) (Mj.op f) :=
      M.dis_map_eq_sum T.ψ_unit N Mj _ _
    rw [hd, Finset.sum_comm]
    refine Finset.sum_le_sum fun f _ => ?_
    split_ifs with hbl
    · exact Finset.sum_nonneg fun g _ => mul_nonneg (by split_ifs <;> norm_num)
        (M.bornProb_nonneg (N.op_nonneg g) (Mj.op_nonneg f))
    · simp only [β]
      rw [M.bornProb_one_left N]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [if_neg (Ne.symm (ne_liftBlk_of_not P hk hbl (g 0))), one_mul]
  have hev : gcEvB V n P hk S S' check B T hL x = ∑ f, rejFrac V n P hk check y f * β f := by
    simp only [gcEvB, rejFrac, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [β, Mj, y]
    split_ifs <;> ring
  have hpt : ∀ f, (if (V.seeded n B').gameCheck (.oracle, y) (decO P hk B' dec f) = true then 0
        else β f)
      ≤ ∑ i : Fin 5, (if f (blk P i) = liftBlk P hk i
          ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
        + 2 * (rejFrac V n P hk check y f * β f) := by
    intro f
    have hsum0 : 0 ≤ ∑ i : Fin 5, (if f (blk P i) = liftBlk P hk i
        ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hβ0 f]
    have hr0 := mul_nonneg (rejFrac_nonneg V n P hk check y f) (hβ0 f)
    split_ifs with hg
    · linarith
    · by_cases hbl : BlockLocal P hk f
      · have h1 := one_le_two_mul_rejFrac V n P hk check B' dec hgc y f hbl hg
        nlinarith [hβ0 f]
      · simp only [BlockLocal, not_forall] at hbl
        obtain ⟨i, hi⟩ := hbl
        have hle : (if f (blk P i) = liftBlk P hk i
            ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
            ≤ ∑ i : Fin 5, (if f (blk P i) = liftBlk P hk i
              ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f) :=
          Finset.single_le_sum (f := fun i => if f (blk P i) = liftBlk P hk i
              ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
            (fun i _ => by split_ifs <;> simp [hβ0 f]) (Finset.mem_univ i)
        rw [if_neg hi] at hle
        linarith
  calc gcB V n P hk S S' check B T hL B' dec y
      ≤ ∑ f, (∑ i : Fin 5, (if f (blk P i) = liftBlk P hk i
          ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
        + 2 * (rejFrac V n P hk check y f * β f)) := Finset.sum_le_sum fun f _ => hpt f
    _ = ∑ i : Fin 5, ∑ f, (if f (blk P i) = liftBlk P hk i
          ((f (blk P i)).blockPoly (blockEmb (P := P) i)) then 0 else β f)
        + 2 * gcEvB V n P hk S S' check B T hL x := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, hev, Finset.mul_sum]
    _ ≤ _ := by
        have := Finset.sum_le_sum fun i (_ : i ∈ univ) => hdis i
        linarith

/-! ## The value of the decoded strategy -/

theorem one_sub_value_nonneg : 0 ≤ 1 - T.value := sub_nonneg.mpr (T.value_le_one)

theorem err1_nonneg : 0 ≤ err1 V n P hk S S' check B T :=
  Simul.deltaSim_nonneg _ _ _ _ <| by
    have := one_sub_value_nonneg V n P hk S S' check B T; positivity

theorem err6_nonneg : 0 ≤ err6 V n P hk S S' check B T :=
  Simul.deltaSim_nonneg _ _ _ _ <| by
    have := one_sub_value_nonneg V n P hk S S' check B T; positivity

/-- The combined error of the decoded strategy's analysis. -/
def errD : ℝ :=
  11 * (err6 V n P hk S S' check B T + 2916 * (1 - T.value) + err1 V n P hk S S' check B T)
    + errSZ P hk

theorem sum_disPolyA_le' (i : Fin 5) :
    ∑ x, disPolyA V n P hk S S' check B T hL i x
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * errD V n P hk S S' check B T :=
  sum_disPolyA_le V n P hk S S' check B T hL i

theorem sum_disPolyB_le' (i : Fin 5) :
    ∑ x, disPolyB V n P hk S S' check B T hL i x
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * errD V n P hk S S' check B T := by
  have h := sum_disPolyB_le V n P hk S S' check B T hL i
  unfold errD
  linarith

/-- **Alice's oracles' game checks**, summed over the oracle halves. -/
theorem sum_gcA_le (hgc : PcpSound V n P hk check B' dec) :
    ∑ x, gcA V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval x)
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * (7 * errD V n P hk S S' check B T) := by
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    gcA_le V n P hk S S' check B T hL B' dec hgc x
  have h2 := sum_gcEvA_le V n P hk S S' check B T hL
  have h3 : ∑ i : Fin 5, ∑ x, disPolyA V n P hk S S' check B T hL i x
      ≤ ∑ _i : Fin 5, Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * errD V n P hk S S' check B T :=
    Finset.sum_le_sum fun i _ => sum_disPolyA_le' V n P hk S S' check B T hL i
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have hX : (0 : ℝ) ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) := by positivity
  have he1 := err1_nonneg V n P hk S S' check B T
  have hsz := errSZ_nonneg P hk
  have hθ := one_sub_value_nonneg V n P hk S S' check B T
  have he6 := err6_nonneg V n P hk S S' check B T
  have hG : err6 V n P hk S S' check B T + 2916 * (1 - T.value)
      ≤ errD V n P hk S S' check B T := by unfold errD; linarith
  have := mul_le_mul_of_nonneg_left hG hX
  push_cast at h3
  nlinarith

/-- **Bob's oracles' game checks**, summed over the oracle halves. -/
theorem sum_gcB_le (hgc : PcpSound V n P hk check B' dec) :
    ∑ x, gcB V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval x)
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * (7 * errD V n P hk S S' check B T) := by
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    gcB_le V n P hk S S' check B T hL B' dec hgc x
  have h2 := sum_gcEvB_le V n P hk S S' check B T hL
  have h3 : ∑ i : Fin 5, ∑ x, disPolyB V n P hk S S' check B T hL i x
      ≤ ∑ _i : Fin 5, Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * errD V n P hk S S' check B T :=
    Finset.sum_le_sum fun i _ => sum_disPolyB_le' V n P hk S S' check B T hL i
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have hX : (0 : ℝ) ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) := by positivity
  have he1 := err1_nonneg V n P hk S S' check B T
  have hsz := errSZ_nonneg P hk
  have hθ := one_sub_value_nonneg V n P hk S S' check B T
  have he6 := err6_nonneg V n P hk S S' check B T
  have hG : err6 V n P hk S S' check B T + 2916 * (1 - T.value)
      ≤ errD V n P hk S S' check B T := by unfold errD; linarith
  have := mul_le_mul_of_nonneg_left hG hX
  push_cast at h3
  nlinarith

/-- **The two oracles' `J` disagree** at most the sixth copy's extraction error, on average. -/
theorem sum_dis_JA_JB_le :
    ∑ x, M.dis (JA V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval x))
        (JB V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval x))
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * err6 V n P hk S S' check B T := by
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_deltaSim6_le V n P hk S S' check B T)
  obtain ⟨-, -, h3⟩ := ext6_spec V n P hk S S' check B T hL
    ((roleFamily (V.sampler.cl n) .oracle).eval x)
  have := M.sum_dis_le_of_inconsistency T.ψ_unit _ _ h3
  simpa using this

/-- **Two isolated players' `G` disagree** at most copy `i`'s extraction error, on average. -/
theorem sum_dis_GA_GB_le (i : Fin 5) :
    ∑ x, M.dis (GA1 V n P hk S S' check B T hL (roleOf i) i
        ((roleFamily (V.sampler.cl n) (roleOf i)).eval x))
        (GB1 V n P hk S S' check B T hL (roleOf i) i
          ((roleFamily (V.sampler.cl n) (roleOf i)).eval x))
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * err1 V n P hk S S' check B T := by
  refine le_trans (Finset.sum_le_sum fun x _ => ?_)
    (sum_deltaSim1_le V n P hk S S' check B T (ldStep_roleOf i))
  obtain ⟨-, -, h3⟩ := ext1_spec V n P hk S S' check B T hL (roleOf i) i
    ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)
  have := M.sum_dis_le_of_inconsistency T.ψ_unit _ _ h3
  simpa using this

omit [NeZero P.m] [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
variable (M) in
/-- **The failure of a strategy for a typed oracularized game** is the average, over the ordered
pairs of roles and the seed, of its failure at the questions they determine. -/
theorem one_sub_povmValue_typed {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ' : ℕ}
    (L : Player → CL.CLFun CL.𝔽₂ ι (ℓ' + 1)) {A' : Type*} [Fintype A']
    (D' : CL.Detyping.Question Role ι → CL.Detyping.Question Role ι → A' → A' → Bool)
    (MA : CL.Detyping.Question Role ι → POVMIn A' 𝒜)
    (MB : CL.Detyping.Question Role ι → POVMIn A' ℬ) :
    1 - M.povmValue (CL.Detyping.typedGame roleGraph roleGraph_nonempty (fun _ => roleFamily L) D')
        MA MB
      = (9 * Fintype.card (ι → CL.𝔽₂) : ℝ)⁻¹ * ∑ z : ι → CL.𝔽₂, ∑ u : Role, ∑ v : Role,
          M.condFail (CL.Detyping.typedGame roleGraph roleGraph_nonempty (fun _ => roleFamily L) D')
            MA MB (u, (roleFamily L u).eval z) (v, (roleFamily L v).eval z) := by
  rw [M.one_sub_povmValue_eq]
  change ∑ p, ∑ q, SampledGame.dist
    (CL.Detyping.typedQuestion (E := roleGraph) (fun _ => roleFamily L) false)
    (CL.Detyping.typedQuestion (E := roleGraph) (fun _ => roleFamily L) true) p q * _ = _
  rw [SampledGame.sum_dist_mul, Fintype.card_congr SeededGame.typedSeedEquiv,
    SeededGame.card_role_prod_prod, div_eq_inv_mul]
  congr 1
  rw [← Fintype.sum_equiv SeededGame.typedSeedEquiv.symm _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  rfl

/-- **The decoded strategy's failure** at a seed, over the nine ordered pairs of roles. -/
theorem sum_roles_condFail_le (hgc : PcpSound V n P hk check B' dec)
    (z : Fin (V.sampler.dim n) → 𝔽₂) :
    ∑ u : Role, ∑ v : Role, M.condFail (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec) (u, (roleFamily (V.sampler.cl n) u).eval z)
        (v, (roleFamily (V.sampler.cl n) v).eval z)
      ≤ 3 * gcA V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval z)
        + 3 * gcB V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval z)
        + M.dis
            (JA V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval z))
            (JB V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval z))
        + (disPolyA V n P hk S S' check B T hL 0 z + disPolyA V n P hk S S' check B T hL 1 z
          + disPolyB V n P hk S S' check B T hL 0 z + disPolyB V n P hk S S' check B T hL 1 z)
        + M.dis (GA1 V n P hk S S' check B T hL (roleOf 0) 0
            ((roleFamily (V.sampler.cl n) (roleOf 0)).eval z))
            (GB1 V n P hk S S' check B T hL (roleOf 0) 0
              ((roleFamily (V.sampler.cl n) (roleOf 0)).eval z))
        + M.dis (GA1 V n P hk S S' check B T hL (roleOf 1) 1
            ((roleFamily (V.sampler.cl n) (roleOf 1)).eval z))
            (GB1 V n P hk S S' check B T hL (roleOf 1) 1
              ((roleFamily (V.sampler.cl n) (roleOf 1)).eval z)) := by
  have hgA := gcA_le V n P hk S S' check B T hL B' dec hgc z
  have hgB := gcB_le V n P hk S S' check B T hL B' dec hgc z
  simp only [Role.sum_eq]
  have := condFail_OO_le V n P hk S S' check B T hL B' dec
    ((roleFamily (V.sampler.cl n) .oracle).eval z)
  have := condFail_Oa_le V n P hk S S' check B T hL B' dec z
  have := condFail_Ob_le V n P hk S S' check B T hL B' dec z
  have := condFail_aO_le V n P hk S S' check B T hL B' dec z
  have := condFail_bO_le V n P hk S S' check B T hL B' dec z
  have := condFail_aa_le V n P hk S S' check B T hL B' dec
    ((roleFamily (V.sampler.cl n) .alice).eval z)
  have := condFail_bb_le V n P hk S S' check B T hL B' dec
    ((roleFamily (V.sampler.cl n) .bob).eval z)
  have := condFail_ab_le V n P hk S S' check B T hL B' dec
    ((roleFamily (V.sampler.cl n) .alice).eval z)
    ((roleFamily (V.sampler.cl n) .bob).eval z)
  have := condFail_ba_le V n P hk S S' check B T hL B' dec
    ((roleFamily (V.sampler.cl n) .bob).eval z)
    ((roleFamily (V.sampler.cl n) .alice).eval z)
  have hg0 :
      0 ≤ gcA V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval z) :=
    Finset.sum_nonneg fun f _ => by
      split_ifs
      · exact le_refl 0
      · exact M.bornProb_nonneg ((JA V n P hk S S' check B T hL _).op_nonneg f) zero_le_one
  have hg1 :
      0 ≤ gcB V n P hk S S' check B T hL B' dec ((roleFamily (V.sampler.cl n) .oracle).eval z) :=
    Finset.sum_nonneg fun f _ => by
      split_ifs
      · exact le_refl 0
      · exact M.bornProb_nonneg zero_le_one ((JB V n P hk S S' check B T hL _).op_nonneg f)
  change _ ≤ _ + M.dis (GA1 V n P hk S S' check B T hL (roleOf 0) 0
            ((roleFamily (V.sampler.cl n) .alice).eval z))
            (GB1 V n P hk S S' check B T hL (roleOf 0) 0
              ((roleFamily (V.sampler.cl n) .alice).eval z))
        + M.dis (GA1 V n P hk S S' check B T hL (roleOf 1) 1
            ((roleFamily (V.sampler.cl n) .bob).eval z))
            (GB1 V n P hk S S' check B T hL (roleOf 1) 1
              ((roleFamily (V.sampler.cl n) .bob).eval z))
  linarith

/-- **The decoded strategy fails the typed oracularized game** with probability at most `6` times
the combined error, given the PCP's soundness in the form `hgc`. -/
theorem one_sub_povmValue_decoded_le (hgc : PcpSound V n P hk check B' dec) :
    1 - M.povmValue (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
        (MBo V n P hk S S' check B T hL B' dec)
      ≤ 6 * errD V n P hk S S' check B T := by
  rw [one_sub_povmValue_typed M]
  have h := Finset.sum_le_sum fun z (_ : z ∈ univ) =>
    sum_roles_condFail_le V n P hk S S' check B T hL B' dec hgc z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hA := sum_gcA_le V n P hk S S' check B T hL B' dec hgc
  have hB := sum_gcB_le V n P hk S S' check B T hL B' dec hgc
  have hJ := sum_dis_JA_JB_le V n P hk S S' check B T hL
  have hG0 := sum_dis_GA_GB_le V n P hk S S' check B T hL 0
  have hG1 := sum_dis_GA_GB_le V n P hk S S' check B T hL 1
  have hA0 := sum_disPolyA_le' V n P hk S S' check B T hL 0
  have hA1 := sum_disPolyA_le' V n P hk S S' check B T hL 1
  have hB0 := sum_disPolyB_le' V n P hk S S' check B T hL 0
  have hB1 := sum_disPolyB_le' V n P hk S S' check B T hL 1
  have he1 := err1_nonneg V n P hk S S' check B T
  have he6 := err6_nonneg V n P hk S S' check B T
  have hsz := errSZ_nonneg P hk
  have hθ := one_sub_value_nonneg V n P hk S S' check B T
  have hD : 11 * (err6 V n P hk S S' check B T + err1 V n P hk S S' check B T)
      ≤ errD V n P hk S S' check B T := by unfold errD; linarith
  set X : ℝ := (Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) : ℝ) with hX
  have hXpos : 0 < X := by rw [hX]; exact_mod_cast Fintype.card_pos
  have htot : ∑ z, ∑ u : Role, ∑ v : Role, M.condFail (oGame V n B')
      (MAo V n P hk S S' check B T hL B' dec) (MBo V n P hk S S' check B T hL B' dec)
      (u, (roleFamily (V.sampler.cl n) u).eval z) (v, (roleFamily (V.sampler.cl n) v).eval z)
      ≤ X * (54 * errD V n P hk S S' check B T) := by
    have hXe1 := mul_le_mul_of_nonneg_left hD hXpos.le
    nlinarith
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-! ## The input verifier's value -/

omit [NeZero P.m] in
theorem errSZ_pos : 0 < errSZ P hk := by
  have h1 := one_le_dPcp
  have h5 : 5 ≤ P.m' := by simp only [PcpParams.m']; omega
  have hq : 0 < Fintype.card (Fq P hk) := Fintype.card_pos
  unfold errSZ
  have : (5 : ℝ) ≤ P.m' := by exact_mod_cast h5
  have : (1 : ℝ) ≤ dPcp := by exact_mod_cast h1
  positivity

theorem errD_pos : 0 < errD V n P hk S S' check B T := by
  have := err1_nonneg V n P hk S S' check B T
  have := err6_nonneg V n P hk S S' check B T
  have := one_sub_value_nonneg V n P hk S S' check B T
  have := errSZ_pos P hk
  unfold errD
  positivity

include hL in
/-- **The input verifier's value** is close to `1`, in a value model where oracularization is
sound and which dominates the model: the decoded strategy is a projective strategy in the model,
on the typed strategy's state, for the typed oracularized game, and fails it with probability at
most `6` times the combined error. No dilation is needed, since the decoded measurements are
coarse-grainings of the extracted projective ones (`MAo_proj`). -/
theorem val_ge_decoded {ω : ValueModel} (hω : ω.OracularSound) (hdom : ω.Dominates M)
    (hgc : PcpSound V n P hk check B' dec) :
    1 - 24 * √(7 * errD V n P hk S S' check B T) ≤ V.val ω n B' := by
  have hpos := errD_pos V n P hk S S' check B T
  refine V.val_ge_of_typed hω n B' ((V.seeded n B').oaccepts) (fun _ a => a)
    (fun _ _ _ _ h => h) (by positivity) ?_
  have h1 := one_sub_povmValue_decoded_le V n P hk S S' check B T hL B' dec hgc
  have h2 := hdom (oGame V n B') (decoded V n P hk S S' check B T hL B' dec)
  change 1 - M.povmValue (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
    (MBo V n P hk S S' check B T hL B' dec) ≤ _ at h1
  change M.povmValue (oGame V n B') (MAo V n P hk S S' check B T hL B' dec)
    (MBo V n P hk S S' check B T hL B' dec) ≤ _ at h2
  linarith

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.StageProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The stage programs of a copy of the PCP sampler

Piece AR-3d of `planning/answer-reduction.md`: polynomial-time functions answering the queries
of one copy of the seeded test, on the three runs of `k`-bit blocks (`MIPRE/Background/
AnswerReduction/Layout`). A copy is described by its offset `o`, length `sz = 2^jw`, selector
width `jw` and seed index `c`, all in unary (`Desc`), and a test type numbered `0, 1, 2`.

The answers are first written as plain functions of the blocks (`margL`, `linL`, `facL`),
with the field arithmetic done by the introspection stage programs (`selectedDirectionProg`,
`axisRepresentativeProg`, `lineRepresentativeProg`); `copyProg` computes them.
-/

noncomputable section

namespace MIPRE.AnswerReduction.StageProg

open Cost Cost.PolyTimeFun Pcp Introspection.SeededLineProgram Introspection.LineProgram

/-- A copy: offset, length, selector width and seed index, in unary. -/
abbrev Desc := Unary × Unary × Unary × Unary

/-- The three runs of blocks: point, direction, seeds. -/
abbrev Blocks := List BitStr × List BitStr × List BitStr

/-! ## The answers, as functions of the blocks -/

section Spec

variable (k : Unary) (d : Desc) (τ : ℕ)

/-- The zero field element. -/
def zb : BitStr := k.map fun _ => false

/-- Every block replaced by zero. -/
def zeroed (l : List BitStr) : List BitStr := l.map fun _ => zb k

/-- The copy's seed. -/
def seedOf (seeds : List BitStr) : BitStr := (seeds.drop d.2.2.2.length).headD []

/-- The selected direction of a diagonal line. -/
def selDirL (s : BitStr) (w : List BitStr) : List BitStr :=
  selectedDirectionProg ((k, d.2.2.1, s), w)

/-- The third stage's map of the point register. -/
def ptMapL (s : BitStr) (dir w : List BitStr) : List BitStr :=
  if τ = 1 then axisRepresentativeProg ((k, d.2.2.1, s), w)
  else if τ = 2 then lineRepresentativeProg (k, w, dir) else w

/-- The seed run of the first stage. -/
def seedOut (s : BitStr) (seeds : List BitStr) : List BitStr :=
  if τ = 0 then zeroed k seeds else placeL (zb k) d.2.2.2.length [s] seeds

/-- The direction run of the second stage. -/
def dirOut (s : BitStr) (dirs : List BitStr) : List BitStr :=
  if τ = 2 then placeL (zb k) d.1.length (selDirL k d s (sliceL d.1.length d.2.1.length dirs)) dirs
  else zeroed k dirs

/-- The point run of the third stage. -/
def ptOut (s : BitStr) (dir pts : List BitStr) : List BitStr :=
  placeL (zb k) d.1.length (ptMapL k d τ s dir (sliceL d.1.length d.2.1.length pts)) pts

/-- **The marginal** at level `j`. -/
def margL (j : ℕ) (x : Blocks) : Blocks :=
  let s := seedOf d x.2.2
  (if 3 ≤ j then ptOut k d τ s (selDirL k d s (sliceL d.1.length d.2.1.length x.2.1)) x.1
    else zeroed k x.1,
   if 2 ≤ j then dirOut k d τ s x.2.1 else zeroed k x.2.1,
   seedOut k d τ s x.2.2)

/-- **The stage map** at level `j`, from the prefix `u`, applied to `y`. -/
def linL (j : ℕ) (u y : Blocks) : Blocks :=
  if j = 1 then (zeroed k y.1, zeroed k y.2.1, seedOut k d τ (seedOf d y.2.2) y.2.2)
  else if j = 2 then (zeroed k y.1, dirOut k d τ (seedOf d u.2.2) y.2.1, zeroed k y.2.2)
  else if j = 3 then
    (ptOut k d τ (seedOf d u.2.2) (sliceL d.1.length d.2.1.length u.2.1) y.1, zeroed k y.2.1,
      zeroed k y.2.2)
  else (zeroed k y.1, zeroed k y.2.1, zeroed k y.2.2)

/-- The block of `k` copies of a bit. -/
def blk (b : Bool) : BitStr := k.map fun _ => b

/-- **The factor space** at level `j`, as blocks of indicator bits. -/
def facL (j : ℕ) (u : Blocks) : Blocks :=
  if j = 1 then (u.1.map fun _ => blk k false, u.2.1.map fun _ => blk k false,
    placeL (blk k false) d.2.2.2.length [blk k true] u.2.2)
  else if j = 2 then (u.1.map fun _ => blk k false,
    placeL (blk k false) d.1.length (List.replicate d.2.1.length (blk k true)) u.2.1,
    u.2.2.map fun _ => blk k false)
  else if j = 3 then (u.1.map fun _ => blk k true,
    placeL (blk k true) d.1.length (List.replicate d.2.1.length (blk k false)) u.2.1,
    placeL (blk k true) d.2.2.2.length [blk k false] u.2.2)
  else (u.1.map fun _ => blk k false, u.2.1.map fun _ => blk k false,
    u.2.2.map fun _ => blk k false)

/-- The runs of a bit string of `2m' + 6` blocks of `k` bits. -/
def blocksOf (m' : Unary) (z : BitStr) : Blocks :=
  let l := Introspection.BinaryBlock.splitBlocks (m'.length + (m'.length + 6)) k.length z
  (l.take m'.length, (l.drop m'.length).take m'.length, (l.drop m'.length).drop m'.length)

/-- The bits of three runs. -/
def bitsOf (x : Blocks) : BitStr := (x.1 ++ x.2.1 ++ x.2.2).flatten

/-- **The answer of a copy** to a query of kind `kind` at level `j` with vectors `u`, `y`. -/
def copyAnswer (m' : Unary) (kind j : ℕ) (u y : BitStr) : BitStr :=
  if kind = 1 then bitsOf (margL k d τ j (blocksOf k m' u))
  else if kind = 2 then bitsOf (linL k d τ j (blocksOf k m' u) (blocksOf k m' y))
  else if kind = 3 then bitsOf (facL k d j (blocksOf k m' u))
  else []

end Spec

/-! ## The programs -/

/-- Placing, as a program: `(fill, o, w, l) ↦ placeL fill o w l`. -/
def placeP : PolyTimeFun (BitStr × Unary × List BitStr × List BitStr) (List BitStr) :=
  let fill := fst
  let o := fst.comp snd
  let w := fst.comp (snd.comp snd)
  let l := snd.comp (snd.comp snd)
  ap₂ append (ap₂ append ((mapWith snd).comp ((take.comp (l.pair o)).pair fill)) w)
    ((mapWith snd).comp ((drop.comp (l.pair (ap₂ append o (length.comp w)))).pair fill))

@[simp] theorem placeP_apply (fill : BitStr) (o : Unary) (w l : List BitStr) :
    placeP (fill, o, w, l) = placeL fill o.length w l := by
  simp only [placeP, ap₂_apply, append_apply, comp_apply, mapWith_apply, pair_apply, take_apply,
    fst_apply, snd_apply, drop_apply, length_apply, List.length_append, length_unary, placeL]

/-- Slicing, as a program: `(o, sz, l) ↦ sliceL o sz l`. -/
def sliceP : PolyTimeFun (Unary × Unary × List BitStr) (List BitStr) :=
  take.comp ((drop.comp ((snd.comp snd).pair fst)).pair (fst.comp snd))

@[simp] theorem sliceP_apply (o sz : Unary) (l : List BitStr) :
    sliceP (o, sz, l) = sliceL o.length sz.length l := rfl

/-- The input of a copy's program: `(k, d, τ, m', kind, j, u, y)`. -/
abbrev Input := Unary × Desc × ℕ × Unary × ℕ × ℕ × BitStr × BitStr

section Prog

def kI : PolyTimeFun Input Unary := fst
def dI : PolyTimeFun Input Desc := fst.comp snd
def τI : PolyTimeFun Input ℕ := fst.comp (snd.comp snd)
def mI : PolyTimeFun Input Unary := fst.comp (snd.comp (snd.comp snd))
def kindI : PolyTimeFun Input ℕ := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def jI : PolyTimeFun Input ℕ := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
def uI : PolyTimeFun Input BitStr :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
def yI : PolyTimeFun Input BitStr :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
def oI : PolyTimeFun Input Unary := fst.comp dI
def szI : PolyTimeFun Input Unary := fst.comp (snd.comp dI)
def jwI : PolyTimeFun Input Unary := fst.comp (snd.comp (snd.comp dI))
def cI : PolyTimeFun Input Unary := snd.comp (snd.comp (snd.comp dI))

def zbP : PolyTimeFun Input BitStr := (map (const false)).comp kI
def blkP (b : Bool) : PolyTimeFun Input BitStr := (map (const b)).comp kI
def zeroedP (l : PolyTimeFun Input (List BitStr)) : PolyTimeFun Input (List BitStr) :=
  (mapWith snd).comp (l.pair zbP)
def isτ (t : ℕ) : PolyTimeFun Input Bool := ap₂ SAT.ArrayProg.eqNat τI (const t)

def blocksP (z : PolyTimeFun Input BitStr) : PolyTimeFun Input Blocks :=
  let n := ap₂ append mI (ap₂ append mI (const (unary 6)))
  let l := Introspection.BinaryBlock.splitBlocksProg.comp (n.pair (kI.pair z))
  (take.comp (l.pair mI)).pair ((take.comp ((drop.comp (l.pair mI)).pair mI)).pair
    (drop.comp ((drop.comp (l.pair mI)).pair mI)))

def seedOfP (seeds : PolyTimeFun Input (List BitStr)) : PolyTimeFun Input BitStr :=
  (headD []).comp (drop.comp (seeds.pair cI))

def selDirP (s : PolyTimeFun Input BitStr) (w : PolyTimeFun Input (List BitStr)) :
    PolyTimeFun Input (List BitStr) :=
  selectedDirectionProg.comp ((kI.pair (jwI.pair s)).pair w)

def ptMapP (s : PolyTimeFun Input BitStr) (dir w : PolyTimeFun Input (List BitStr)) :
    PolyTimeFun Input (List BitStr) :=
  ite (isτ 1) (axisRepresentativeProg.comp ((kI.pair (jwI.pair s)).pair w))
    (ite (isτ 2) (lineRepresentativeProg.comp (kI.pair (w.pair dir))) w)

def sliceI (l : PolyTimeFun Input (List BitStr)) : PolyTimeFun Input (List BitStr) :=
  sliceP.comp (oI.pair (szI.pair l))

def seedOutP (s : PolyTimeFun Input BitStr) (seeds : PolyTimeFun Input (List BitStr)) :
    PolyTimeFun Input (List BitStr) :=
  ite (isτ 0) (zeroedP seeds) (placeP.comp (zbP.pair (cI.pair ((s.cons (const [])).pair seeds))))

def dirOutP (s : PolyTimeFun Input BitStr) (dirs : PolyTimeFun Input (List BitStr)) :
    PolyTimeFun Input (List BitStr) :=
  ite (isτ 2) (placeP.comp (zbP.pair (oI.pair ((selDirP s (sliceI dirs)).pair dirs))))
    (zeroedP dirs)

def ptOutP (s : PolyTimeFun Input BitStr) (dir pts : PolyTimeFun Input (List BitStr)) :
    PolyTimeFun Input (List BitStr) :=
  placeP.comp (zbP.pair (oI.pair ((ptMapP s dir (sliceI pts)).pair pts)))

def margP (x : PolyTimeFun Input Blocks) : PolyTimeFun Input Blocks :=
  let pts := fst.comp x
  let dirs := fst.comp (snd.comp x)
  let seeds := snd.comp (snd.comp x)
  let s := seedOfP seeds
  (ite (ap₂ leNat (const 3) jI) (ptOutP s (selDirP s (sliceI dirs)) pts) (zeroedP pts)).pair
    ((ite (ap₂ leNat (const 2) jI) (dirOutP s dirs) (zeroedP dirs)).pair (seedOutP s seeds))

def isJ (t : ℕ) : PolyTimeFun Input Bool := ap₂ SAT.ArrayProg.eqNat jI (const t)

def linP (u y : PolyTimeFun Input Blocks) : PolyTimeFun Input Blocks :=
  let ypts := fst.comp y
  let ydirs := fst.comp (snd.comp y)
  let yseeds := snd.comp (snd.comp y)
  let su := seedOfP (snd.comp (snd.comp u))
  ite (isJ 1) ((zeroedP ypts).pair ((zeroedP ydirs).pair (seedOutP (seedOfP yseeds) yseeds)))
    (ite (isJ 2) ((zeroedP ypts).pair ((dirOutP su ydirs).pair (zeroedP yseeds)))
      (ite (isJ 3) ((ptOutP su (sliceI (fst.comp (snd.comp u))) ypts).pair
          ((zeroedP ydirs).pair (zeroedP yseeds)))
        ((zeroedP ypts).pair ((zeroedP ydirs).pair (zeroedP yseeds)))))

def constBlk (b : Bool) (l : PolyTimeFun Input (List BitStr)) : PolyTimeFun Input (List BitStr) :=
  (mapWith snd).comp (l.pair (blkP b))

def facP (u : PolyTimeFun Input Blocks) : PolyTimeFun Input Blocks :=
  let pts := fst.comp u
  let dirs := fst.comp (snd.comp u)
  let seeds := snd.comp (snd.comp u)
  ite (isJ 1) ((constBlk false pts).pair ((constBlk false dirs).pair
      (placeP.comp ((blkP false).pair (cI.pair (((blkP true).cons (const [])).pair seeds))))))
    (ite (isJ 2) ((constBlk false pts).pair ((placeP.comp ((blkP false).pair (oI.pair
        ((replicate.comp (szI.pair (blkP true))).pair dirs)))).pair (constBlk false seeds)))
      (ite (isJ 3) ((constBlk true pts).pair ((placeP.comp ((blkP true).pair (oI.pair
          ((replicate.comp (szI.pair (blkP false))).pair dirs)))).pair
          (placeP.comp ((blkP true).pair (cI.pair (((blkP false).cons (const [])).pair seeds))))))
        ((constBlk false pts).pair ((constBlk false dirs).pair (constBlk false seeds)))))

def bitsP (x : PolyTimeFun Input Blocks) : PolyTimeFun Input BitStr :=
  Introspection.BinaryBlock.flattenProg.comp
    (ap₂ append (ap₂ append (fst.comp x) (fst.comp (snd.comp x))) (snd.comp (snd.comp x)))

def isKind (t : ℕ) : PolyTimeFun Input Bool := ap₂ SAT.ArrayProg.eqNat kindI (const t)

/-- **The program of a copy.** -/
def copyProg : PolyTimeFun Input BitStr :=
  ite (isKind 1) (bitsP (margP (blocksP uI)))
    (ite (isKind 2) (bitsP (linP (blocksP uI) (blocksP yI)))
      (ite (isKind 3) (bitsP (facP (blocksP uI))) (const [])))

end Prog

section Apply

variable (x : Input)

theorem blocksP_apply (z : PolyTimeFun Input BitStr) :
    blocksP z x = blocksOf (kI x) (mI x) (z x) := by
  simp only [blocksP, blocksOf, pair_apply, comp_apply, take_apply, drop_apply, ap₂_apply,
    append_apply, const_apply, Introspection.BinaryBlock.splitBlocksProg_apply,
    List.length_append, length_unary]

theorem ptMapP_apply (s : PolyTimeFun Input BitStr) (dir w : PolyTimeFun Input (List BitStr)) :
    ptMapP s dir w x = ptMapL (kI x) (dI x) (τI x) (s x) (dir x) (w x) := by
  simp only [ptMapP, ptMapL, PolyTimeFun.ite_apply, isτ, ap₂_apply, SAT.ArrayProg.eqNat_apply,
    const_apply, decide_eq_true_eq, comp_apply, pair_apply]
  rfl

theorem seedOutP_apply (s : PolyTimeFun Input BitStr) (seeds : PolyTimeFun Input (List BitStr)) :
    seedOutP s seeds x = seedOut (kI x) (dI x) (τI x) (s x) (seeds x) := by
  simp only [seedOutP, seedOut, PolyTimeFun.ite_apply, isτ, ap₂_apply,
    SAT.ArrayProg.eqNat_apply, const_apply, decide_eq_true_eq, comp_apply, pair_apply,
    cons_apply]
  split_ifs
  · rfl
  · exact placeP_apply _ _ _ _

theorem dirOutP_apply (s : PolyTimeFun Input BitStr) (dirs : PolyTimeFun Input (List BitStr)) :
    dirOutP s dirs x = dirOut (kI x) (dI x) (τI x) (s x) (dirs x) := by
  simp only [dirOutP, dirOut, PolyTimeFun.ite_apply, isτ, ap₂_apply,
    SAT.ArrayProg.eqNat_apply, const_apply, decide_eq_true_eq, comp_apply, pair_apply]
  split_ifs
  · exact placeP_apply _ _ _ _
  · rfl

theorem ptOutP_apply (s : PolyTimeFun Input BitStr) (dir pts : PolyTimeFun Input (List BitStr)) :
    ptOutP s dir pts x = ptOut (kI x) (dI x) (τI x) (s x) (dir x) (pts x) := by
  simp only [ptOutP, ptOut, comp_apply, pair_apply, ptMapP_apply]
  exact placeP_apply _ _ _ _

theorem margP_apply (X : PolyTimeFun Input Blocks) :
    margP X x = margL (kI x) (dI x) (τI x) (jI x) (X x) := by
  simp only [margP, margL, pair_apply, PolyTimeFun.ite_apply, ap₂_apply, leNat_apply,
    const_apply, decide_eq_true_eq, ptOutP_apply, dirOutP_apply, seedOutP_apply, comp_apply]
  rfl

theorem linP_apply (U Y : PolyTimeFun Input Blocks) :
    linP U Y x = linL (kI x) (dI x) (τI x) (jI x) (U x) (Y x) := by
  simp only [linP, linL, pair_apply, PolyTimeFun.ite_apply, isJ, ap₂_apply,
    SAT.ArrayProg.eqNat_apply, const_apply, decide_eq_true_eq, ptOutP_apply, dirOutP_apply,
    seedOutP_apply, comp_apply]
  rfl

theorem facP_apply (U : PolyTimeFun Input Blocks) :
    facP U x = facL (kI x) (dI x) (jI x) (U x) := by
  simp only [facP, facL, pair_apply, PolyTimeFun.ite_apply, isJ, ap₂_apply,
    SAT.ArrayProg.eqNat_apply, const_apply, decide_eq_true_eq, comp_apply, cons_apply,
    placeP_apply, replicate_apply]
  rfl

theorem bitsP_apply (X : PolyTimeFun Input Blocks) : bitsP X x = bitsOf (X x) := rfl

end Apply

theorem copyProg_apply (k : Unary) (d : Desc) (τ : ℕ) (m' : Unary) (kind j : ℕ) (u y : BitStr) :
    copyProg (k, d, τ, m', kind, j, u, y) = copyAnswer k d τ m' kind j u y := by
  simp only [copyProg, copyAnswer, PolyTimeFun.ite_apply, isKind, ap₂_apply,
    SAT.ArrayProg.eqNat_apply, kindI, comp_apply, fst_apply, snd_apply, const_apply,
    decide_eq_true_eq, bitsP_apply, margP_apply, linP_apply, facP_apply, blocksP_apply]
  rfl

end MIPRE.AnswerReduction.StageProg

end

end

/- MIPRE.Background.Tailored.AnswerReduction.SoundSetup -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Soundness of the answer-reduced game: the per-role low-degree games

The first step of the soundness of `𝔄𝔫𝔰ℜ𝔢𝔡` (prop:completeness_soundness_combi_ans_red, II:10487),
for a projective strategy `T` in a bipartite model for the answer-reduced typed game `arGame` on
the CL functions of an answer-reduced sampler (`ArSampler`).

A typed question carries the oracularized input question of its role and a question of the seeded
low-degree test (`ArSampler`): at the seed `(z, w)` of the input sampler and the test's registers,
the question of type `(r, τ)` is `arQr r (oq r z) (ldq τ w)`, the typed question presenting the
role's oracularized question and the test's question of type `τ` of the sample `w` carries
(`eval_seed`). So:

* the typed failure is the average over the `81` type pairs and the seeds `(z, w)` of `T`'s failure
  at those questions (`one_sub_value_eq_sum`), and any set of type pairs weighs at most `81` times
  the typed failure (`sum_edges_le`);
* `T` played at one role and one oracularized question, through `arQr` and the reading `decAns` of
  the role's codewords, is a strategy for the seeded low-degree test with one codeword per slot of
  the role (`roleStrat`): the typed data's low-degree check is the test's predicate
  (`arDt_role`), so it loses no acceptance;
* its failures average, over the seeds of the input sampler, to at most `9` times the typed
  failure (`sum_one_sub_value_roleStrat_le`): a role's nine type pairs are `1/9` of the `81`, and
  the registers of a uniform vector carry a uniform sample (`Regs.sum_sampleOf_retype`, with
  multiplicity `1`, the test's registers being all of `F_q^{D}`).

The paper runs the test inside its first perturbation (II:10623); its type graph has the
low-degree test's own (`ALine – Point – DLine`), here the complete graph with loops, which changes
the constant only.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset MIPRE.CL MIPRE.CL.CLFun MIPRE.SAT MIPRE.LIDT

/-! ## Vectors and typed questions -/

section Questions

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ}

variable (t ht j) in
/-- The bits of a low-degree vector, in the numbering of a typed question's low-degree half. -/
def ldBits (w : Fin (D j) → Fq t ht) : Fin (D j * t) → 𝔽₂ :=
  reindexEquiv finProdFinEquiv (downsizeEquiv (shoupPowerBasis t ht) w)

variable (t ht j) in
/-- The bits of a low-degree vector, as an equivalence. -/
def ldBitsEquiv : (Fin (D j) → Fq t ht) ≃ (Fin (D j * t) → 𝔽₂) :=
  ((downsizeEquiv (shoupPowerBasis t ht)).trans (reindexEquiv finProdFinEquiv)).toEquiv

theorem ldBitsEquiv_apply (w : Fin (D j) → Fq t ht) : ldBitsEquiv t ht j w = ldBits t ht j w :=
  rfl

theorem append_leftPart_rightPart {a b : ℕ} (x : Fin (a + b) → 𝔽₂) :
    Fin.append (leftPart x) (rightPart x) = x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [leftPart]
  · simp [rightPart]

theorem ldPart_append (rV : ℕ) (y : Fin rV → 𝔽₂) (w : Fin (D j) → Fq t ht) :
    ldPart t ht j rV (Fin.append y (ldBits t ht j w)) = w := by
  simp [ldPart, ldBits]

theorem rolePart_append (rV : ℕ) (y : Fin rV → 𝔽₂) (w : Fin (D j) → Fq t ht) :
    rolePart t j rV (Fin.append y (ldBits t ht j w)) = y := by
  simp [rolePart]

variable {hM : 2 ^ j ∣ Fintype.card (Fq t ht)} (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM)

/-- **The typed question of a question of the low-degree test**, at role `r` and oracularized
question `y`: the low-degree half presents the test's question, the role half is `y`. -/
def arQr (rV : ℕ) (r : Role) (y : Fin rV → 𝔽₂) (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) :
    CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (rV + D j * t)) :=
  ((r, q.ty), Fin.append y (ldBits t ht j ((regs j).embedQ sel q)))

theorem ldQ_arQr (rV : ℕ) (r : Role) (y : Fin rV → 𝔽₂) (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) :
    ldQ t ht j rV sel (arQr sel rV r y q).1.2 (arQr sel rV r y q).2 = q := by
  rw [arQr, ldQ, ldPart_append, LIDT.CL.Regs.questionOf_embedQ]

theorem rolePart_arQr (rV : ℕ) (r : Role) (y : Fin rV → 𝔽₂)
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) : rolePart t j rV (arQr sel rV r y q).2 = y :=
  rolePart_append rV y _

/-- The question of type `τ` of the sample the registers of the low-degree vector `w` carry. -/
abbrev ldq (τ : LIDT.CL.Ty) (w : Fin (D j) → Fq t ht) : LIDT.CL.Question (Fq t ht) (2 ^ j) :=
  ((regs j).sampleOf sel τ w).question hM τ

end Questions

/-! ## The questions of an answer-reduced sampler -/

section Sampler

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM) {ℓV : ℕ} (V : TailoredVerifier ℓV) (n : ℕ)

/-- The oracularized question of role `r` at the seed `z` of the input sampler. -/
abbrev oq (r : Role) (z : V.Questions n) : V.Questions n := ((inSeeded V n).oquestion r z).2

variable {V n} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ}

/-- **The typed question at a seed**: at the seed `(z, w)`, the question of type `(r, τ)` of an
answer-reduced sampler is the typed question presenting the oracularized question of role `r` at
`z` and the low-degree test's question of type `τ` of the sample `w` carries. -/
theorem eval_seed (hP : ArSampler hM sel V n P) (b : Bool) (u : Role × LIDT.CL.Ty)
    (z : V.Questions n) (w : Fin (D j) → Fq t ht) :
    (u, (P b u).eval (Fin.append z (ldBits t ht j w))) =
      arQr sel (V.sampler.dim n) u.1 (oq V n u.1 z) (ldq sel u.2 w) := by
  obtain ⟨r, τ⟩ := u
  have h1 := hP.role b (r, τ) (Fin.append z (ldBits t ht j w))
  have h2 := hP.ld b (r, τ) (Fin.append z (ldBits t ht j w))
  rw [leftPart_append] at h1
  rw [ldPart_append, LIDT.CL.Regs.pres_eval] at h2
  refine Prod.ext (by simp [arQr]) ?_
  have e : ∀ x : Fin (V.sampler.dim n + D j * t) → 𝔽₂,
      rightPart x = ldBits t ht j (ldPart t ht j (V.sampler.dim n) x) := fun x => by
    simp [ldPart, ldBits]
  have hl : leftPart ((P b (r, τ)).eval (Fin.append z (ldBits t ht j w))) = oq V n r z := h1
  have hr : rightPart ((P b (r, τ)).eval (Fin.append z (ldBits t ht j w))) =
      ldBits t ht j ((regs j).embedQ sel (ldq sel τ w)) := by
    rw [e, h2]
  rw [← append_leftPart_rightPart ((P b (r, τ)).eval _), hl, hr]
  rfl

end Sampler

/-! ## The per-role low-degree strategies -/

section Strategy

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}

open Classical in
/-- **The low-degree check of the typed data is the test's predicate**: at two typed questions of
one role presenting questions of the test, an answer pair the typed data accepts reads, through
the role's codewords, as an answer pair the seeded test accepts. -/
theorem arDt_role (r : Role) (y : V.Questions n) (x x' : LIDT.CL.Question (Fq t ht) (2 ^ j))
    {a b : Verifier.Answers B}
    (h : arDt d hM sel L hLM V n Cc hm B (arQr sel _ r y x) (arQr sel _ r y x') a b = true) :
    LIDT.CL.accepts hM x x' (decAns t ht j d L r x.ty a.1)
      (decAns t ht j d L r x'.ty b.1) = true := by
  have h' := (accepts_iff t ht j d L _ sel hLM _ _ _ a.1 b.1).1 (of_decide_eq_true h)
  have h1 := h'.2.2.1 r rfl rfl
  rw [ldQ_arQr, ldQ_arQr] at h1
  exact h1

variable (T : M.ProjStrat (arGame d hM sel L hLM V n Cc hm P B))

/-- **The per-role low-degree strategy** at role `r` and oracularized question `y`: `T` played
through `arQr` and the reading `decAns` of the role's codewords, both players at role `r`. At the
seed `z` of the input sampler the oracularized question is `oq r z`: the seed itself for the
oracle, the original player's question for an isolated player. -/
def roleStrat (r : Role) (y : V.Questions n) :
    M.ProjStrat (LIDT.CL.clGame (F := Fq t ht) (m := 2 ^ j) (d := d)
      (ldc := (slotsOf L r).length) hM) :=
  T.adapt _ (arQr sel _ r y) (arQr sel _ r y) (fun q a => decAns t ht j d L r q.ty a.1)
    (fun q b => decAns t ht j d L r q.ty b.1)

/-- **The per-role failure** is at most the average of `T`'s failures at the typed questions of
the test's samples. -/
theorem one_sub_value_roleStrat_le (r : Role) (y : V.Questions n) :
    1 - (roleStrat T r y).value
      ≤ (∑ sm : LIDT.CL.Sample (Fq t ht) (2 ^ j), T.failAt (arQr sel _ r y (sm.question hM sm.tyA))
          (arQr sel _ r y (sm.question hM sm.tyB)))
        / Fintype.card (LIDT.CL.Sample (Fq t ht) (2 ^ j)) := by
  rw [LIDT.CL.one_sub_value_clGame]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun sm _ => ?_) (by positivity)
  exact BipartiteModel.ProjStrat.failAt_adapt_le T _ _ _ _ _ _ _ fun a b h =>
    arDt_role r y _ _ h

/-! ## The typed failure, by type pair and seed -/

theorem card_ty_sq : Fintype.card ((Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty)) = 81 := rfl

theorem arGraph_edges : CL.Graph.edges arGraph = (univ : Finset ((Role × LIDT.CL.Ty) ×
    (Role × LIDT.CL.Ty))) :=
  Finset.filter_true_of_mem fun _ _ => trivial

theorem card_seeds : (Fintype.card (Fin (V.sampler.dim n + D j * t) → ZMod 2) : ℝ) =
    Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht) := by
  rw [← Fintype.card_congr (Fin.appendEquiv _ _), Fintype.card_prod,
    Fintype.card_congr (ldBitsEquiv t ht j).symm]
  push_cast
  rfl

/-- `T`'s failure at the typed questions of the type pair `uv` at the seed `(z, w)`. -/
def edgeFail (uv : (Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty)) (z : V.Questions n)
    (w : Fin (D j) → Fq t ht) : ℝ :=
  T.failAt (arQr sel _ uv.1.1 (oq V n uv.1.1 z) (ldq sel uv.1.2 w))
    (arQr sel _ uv.2.1 (oq V n uv.2.1 z) (ldq sel uv.2.2 w))

theorem edgeFail_nonneg (uv : (Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty)) (z : V.Questions n)
    (w : Fin (D j) → Fq t ht) : 0 ≤ edgeFail T uv z w :=
  T.failAt_nonneg _ _

omit [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
/-- **The typed failure** is the average over the type pairs and the seeds `(z, w)` of `T`'s
failure at the typed questions they determine. -/
theorem one_sub_value_eq_sum (hP : ArSampler hM sel V n P) :
    1 - T.value = (∑ uv, ∑ z, ∑ w, edgeFail T uv z w) /
      (81 * (Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht))) := by
  have h := CL.Detyping.typed_failure_povm M arGraph arGraph_nonempty P
    (arDt d hM sel L hLM V n Cc hm B) T.PA T.PB
  rw [arGraph_edges, Finset.card_univ, card_ty_sq, card_seeds (V := V) (n := n) (ht := ht)] at h
  refine h.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [← (Fin.appendEquiv _ _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← (ldBitsEquiv t ht j).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e1 := eval_seed sel hP false uv.1 z w
  have e2 := eval_seed sel hP true uv.2 z w
  change M.condFail _ T.PA T.PB (uv.1, (P false uv.1).eval (Fin.append z (ldBits t ht j w)))
    (uv.2, (P true uv.2).eval (Fin.append z (ldBits t ht j w))) = _
  rw [e1, e2]
  rfl

/-- **Any set of type pairs inside the typed failure**: the failures at an injective family of
type pairs, summed over the seeds, add up to at most `81` times the number of seeds times the
typed failure. -/
theorem sum_edges_le (hP : ArSampler hM sel V n P) {ι : Type*} [Fintype ι]
    (e : ι → (Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty)) (he : Function.Injective e) :
    ∑ k, ∑ z, ∑ w, edgeFail T (e k) z w
      ≤ 81 * (Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht)) *
        (1 - T.value) := by
  classical
  have hpos : (0 : ℝ) < 81 * (Fintype.card (V.Questions n) *
      Fintype.card (Fin (D j) → Fq t ht)) := by positivity
  rw [one_sub_value_eq_sum T hP, mul_div_cancel₀ _ hpos.ne']
  calc ∑ k, ∑ z, ∑ w, edgeFail T (e k) z w
      = ∑ uv ∈ Finset.univ.image e, ∑ z, ∑ w, edgeFail T uv z w :=
        (Finset.sum_image (f := fun uv => ∑ z, ∑ w, edgeFail T uv z w)
          fun x _ y _ h => he h).symm
    _ ≤ ∑ uv, ∑ z, ∑ w, edgeFail T uv z w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun uv _ _ =>
          Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ => edgeFail_nonneg T uv z w

/-- **A single type pair inside the typed failure.** -/
theorem sum_edge_le (hP : ArSampler hM sel V n P) (uv : (Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty)) :
    ∑ z, ∑ w, edgeFail T uv z w
      ≤ 81 * (Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht)) *
        (1 - T.value) := by
  have h := sum_edges_le T hP (fun _ : Unit => uv) (fun _ _ _ => rfl)
  rwa [Fintype.sum_unique] at h

/-! ## The per-role failures average to the typed failure -/

theorem card_regs_sub : Fintype.card (Fin (D j)) - (2 * 2 ^ j + 1) = 0 := by
  simp [D]

/-- **The per-role failures average to at most `9` times the typed failure**: a role's nine type
pairs are `1/9` of the `81`, and on them the registers of a uniform vector carry a uniform
sample. -/
theorem sum_one_sub_value_roleStrat_le (hP : ArSampler hM sel V n P) (r : Role) :
    ∑ z, (1 - (roleStrat T r (oq V n r z)).value)
      ≤ Fintype.card (V.Questions n) * (9 * (1 - T.value)) := by
  set Sc : ℝ := (Fintype.card (LIDT.CL.Sample (Fq t ht) (2 ^ j)) : ℝ)
  set Zc : ℝ := (Fintype.card (V.Questions n) : ℝ)
  set Wc : ℝ := (Fintype.card (Fin (D j) → Fq t ht) : ℝ)
  -- a uniform vector's registers carry a uniform sample, with multiplicity `1`
  have hsm : ∀ g : LIDT.CL.Sample (Fq t ht) (2 ^ j) → ℝ,
      ∑ sm, g sm = ∑ a : LIDT.CL.Ty, ∑ b : LIDT.CL.Ty, ∑ w : Fin (D j) → Fq t ht,
        g (((regs j).sampleOf sel a w).retype a b) := by
    intro g
    rw [LIDT.CL.Regs.sum_sampleOf_retype (regs j) sel g, card_regs_sub, pow_zero, one_smul]
  have hS : Sc = 9 * Wc := by
    have h := hsm fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    simp only [Sc, Wc]
    rw [h]
    have h3 : (Fintype.card LIDT.CL.Ty : ℝ) = 3 := by exact_mod_cast (rfl : Fintype.card _ = 3)
    rw [h3]
    ring
  have hW : 0 < Wc := by positivity
  -- the role's nine type pairs
  let e : LIDT.CL.Ty × LIDT.CL.Ty → (Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty) :=
    fun ab => ((r, ab.1), (r, ab.2))
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [e, Prod.mk.injEq, true_and] at h
    rw [h.1, h.2]
  have h9 := sum_edges_le T hP e he
  have hpt : ∀ z, ∑ sm : LIDT.CL.Sample (Fq t ht) (2 ^ j),
      T.failAt (arQr sel _ r (oq V n r z) (sm.question hM sm.tyA))
        (arQr sel _ r (oq V n r z) (sm.question hM sm.tyB))
      = ∑ ab : LIDT.CL.Ty × LIDT.CL.Ty, ∑ w, edgeFail T (e ab) z w := by
    intro z
    rw [hsm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun w _ => ?_
    have hA : (((regs j).sampleOf sel a w).retype a b).question hM
        (((regs j).sampleOf sel a w).retype a b).tyA = ldq sel a w :=
      LIDT.CL.Sample.question_retype hM _ a b a
    have hB : (((regs j).sampleOf sel a w).retype a b).question hM
        (((regs j).sampleOf sel a w).retype a b).tyB = ldq sel b w :=
      (LIDT.CL.Sample.question_retype hM _ a b b).trans
        (LIDT.CL.Sample.question_retype hM ((regs j).sampleOf sel a w) b b b).symm
    simp only [edgeFail, e]
    rw [hA, hB]
  calc ∑ z, (1 - (roleStrat T r (oq V n r z)).value)
      ≤ ∑ z, (∑ ab : LIDT.CL.Ty × LIDT.CL.Ty, ∑ w, edgeFail T (e ab) z w) / Sc :=
        Finset.sum_le_sum fun z _ => (one_sub_value_roleStrat_le T r _).trans_eq (by rw [hpt])
    _ = (∑ ab : LIDT.CL.Ty × LIDT.CL.Ty, ∑ z, ∑ w, edgeFail T (e ab) z w) / Sc := by
        rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ 81 * (Zc * Wc) * (1 - T.value) / Sc := div_le_div_of_nonneg_right h9 (by positivity)
    _ = Zc * (9 * (1 - T.value)) := by
        rw [hS]
        field_simp
        ring

end Strategy

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.SoundExtract -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Soundness of the answer-reduced game: the polynomial measurements

The soundness of the seeded low-degree test in the model (`LIDT.Simul.SoundIn`), applied to each
per-role strategy of `SoundSetup` (II:10623, the first perturbation): at each role `r` and
oracularized question `y`, projective measurements `GA r y`, `GB r y` of tuples of polynomials of
individual degree at most `d` in `M = 2^j` variables, one per codeword of the role, whose
evaluations at a uniform point are consistent with the role's point answers, and which are
consistent with each other, up to `δ_sim` of the per-role failure (`extR_spec`).

Averaged over the seeds of the input sampler, the error is at most `δ_sim` of `9` times the typed
failure (`sum_deltaSimR_le`), by Jensen's inequality (`LIDT.Simul.sum_deltaSim_le`).
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset MIPRE.CL MIPRE.SAT MIPRE.LIDT

variable (t : ℕ) (ht : 1 ≤ t) (j d : ℕ) (L : PcpDims) in
/-- The outcomes of a role's polynomial measurement: a polynomial of individual degree at most
`d` in `2^j` variables for each of the role's codewords. -/
abbrev PolyR (r : Role) : Type :=
  Fin (slotsOf L r).length → LowIndDegPoly (F := Fq t ht) (m := 2 ^ j) (d := d)

variable (t : ℕ) (ht : 1 ≤ t) (j d : ℕ) (L : PcpDims) in
/-- The error of the seeded test's soundness at a role, as a function of its failure. -/
abbrev dS (r : Role) (ε : ℝ) : ℝ :=
  Simul.deltaSim (Fintype.card (Fq t ht)) (2 ^ j) d (slotsOf L r).length ε

theorem card_fq {t : ℕ} (ht : 1 ≤ t) : Fintype.card (Fq t ht) = 2 ^ t :=
  (shoupBinField t ht).card_carrier

theorem one_le_length_slotsOf (L : PcpDims) (r : Role) : 1 ≤ (slotsOf L r).length := by
  cases r <;> simp [slotsOf, rOf, lOf, rSlots]

theorem dS_nonneg {t : ℕ} (ht : 1 ≤ t) (j d : ℕ) (L : PcpDims) (r : Role) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ dS t ht j d L r ε :=
  Simul.deltaSim_nonneg _ _ _ _ hε

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}
  (T : M.ProjStrat (arGame d hM sel L hLM V n Cc hm P B)) (hL : LIDT.Simul.SoundIn M)
  (hd : 1 ≤ d)

/-- The failure of the per-role strategy at role `r` and oracularized question `y`. -/
def epsR (r : Role) (y : V.Questions n) : ℝ := 1 - (roleStrat T r y).value

theorem epsR_nonneg (r : Role) (y : V.Questions n) : 0 ≤ epsR T r y :=
  sub_nonneg.mpr (BipartiteModel.ProjStrat.value_le_one _)

include hL hd in
theorem exists_extR (r : Role) (y : V.Questions n) :
    ∃ GA : POVMIn (PolyR t ht j d L r) 𝒜, ∃ GB : POVMIn (PolyR t ht j d L r) ℬ,
      IsPVMIn GA.op ∧ IsPVMIn GB.op ∧
      M.inconsistency (uniform (Fin (2 ^ j) → Fq t ht))
          (Simul.tuplePOVMAIn hM (roleStrat T r y)) (Simul.evalTuplePOVMIn GB)
          ≤ dS t ht j d L r (epsR T r y)
        ∧ M.inconsistency (uniform (Fin (2 ^ j) → Fq t ht)) (Simul.evalTuplePOVMIn GA)
          (Simul.tuplePOVMBIn hM (roleStrat T r y)) ≤ dS t ht j d L r (epsR T r y)
        ∧ M.inconsistency (uniform Unit) (fun _ => GA) (fun _ => GB)
          ≤ dS t ht j d L r (epsR T r y) :=
  hL (card_fq ht) hM hd (one_le_length_slotsOf L r) (roleStrat T r y) _ (epsR_nonneg T r y)
    (by rw [epsR]; linarith)

/-- **Alice's polynomial measurement** at role `r` and oracularized question `y`. -/
def GA (r : Role) (y : V.Questions n) : POVMIn (PolyR t ht j d L r) 𝒜 :=
  (exists_extR T hL hd r y).choose

/-- **Bob's polynomial measurement** at role `r` and oracularized question `y`. -/
def GB (r : Role) (y : V.Questions n) : POVMIn (PolyR t ht j d L r) ℬ :=
  (exists_extR T hL hd r y).choose_spec.choose

/-- The polynomial measurements are projective. -/
theorem extR_proj (r : Role) (y : V.Questions n) :
    IsPVMIn (GA T hL hd r y).op ∧ IsPVMIn (GB T hL hd r y).op :=
  ⟨(exists_extR T hL hd r y).choose_spec.choose_spec.1,
    (exists_extR T hL hd r y).choose_spec.choose_spec.2.1⟩

/-- **The three conclusions** of the seeded test's soundness at role `r` and question `y`. -/
theorem extR_spec (r : Role) (y : V.Questions n) :
    M.inconsistency (uniform (Fin (2 ^ j) → Fq t ht))
        (Simul.tuplePOVMAIn hM (roleStrat T r y)) (Simul.evalTuplePOVMIn (GB T hL hd r y))
        ≤ dS t ht j d L r (epsR T r y)
      ∧ M.inconsistency (uniform (Fin (2 ^ j) → Fq t ht))
        (Simul.evalTuplePOVMIn (GA T hL hd r y)) (Simul.tuplePOVMBIn hM (roleStrat T r y))
        ≤ dS t ht j d L r (epsR T r y)
      ∧ M.inconsistency (uniform Unit) (fun _ => GA T hL hd r y) (fun _ => GB T hL hd r y)
        ≤ dS t ht j d L r (epsR T r y) :=
  (exists_extR T hL hd r y).choose_spec.choose_spec.2.2

/-- **The averaged error of the seeded test's soundness** at a role: at most `δ_sim` of `9` times
the typed failure. -/
theorem sum_deltaSimR_le (hP : ArSampler hM sel V n P) (r : Role) :
    ∑ z, dS t ht j d L r (epsR T r (oq V n r z))
      ≤ Fintype.card (V.Questions n) * dS t ht j d L r (9 * (1 - T.value)) :=
  Simul.sum_deltaSim_le _ _ _ _ _ (fun _ => epsR_nonneg T _ _)
    (sum_one_sub_value_roleStrat_le T hP r)

end MIPRE.Tailored.AnsRed.Typed

end
end


