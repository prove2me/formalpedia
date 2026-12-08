-- Prove2me | Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP
-- name    : DecCosetMoE_CP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:29.340491+00:00
-- url     : https://prove2.me/theorems/31b4b846-6b8d-5205-b924-a38c5e87ea5f
-- title:
--   Copy protection with correlated challenges (Definitions 23–31, 42–43): CP_Π, unpredictability, point-function, compute-and-compare, pseudorandomness-style and oracular security
-- statement:
--   A copy-protection scheme (Definition 23) has the shape of a UPO scheme; $CP_\Pi$ protects $C$ by obfuscating it (padded to the common size) and evaluates with $\Pi.\mathrm{Eval}$. Circuits are sampled as $C_k$ for $k\leftarrow D_K$. Trivial adversaries send the program to one receiver and $|\perp\rangle$ to the other. Unpredictability-style security (Definitions 25, 30), the point-function experiment and $p^{PF,D}_{triv}$ (Definition 26), compute-and-compare copy protection with distributions $Q_{f,z}$ (Definition 27), pseudorandomness-style samplers and security (Definitions 28–29, 31), with superposition oracle access to $C$ before the split and to $C\setminus x_X$ after (§5.1). Two-point puncturability (Definitions 42–43) via a puncturing algorithm; the UPO kit derived from it (p. 92); identical-challenge samplers.
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Definitions 23–31 pp. 52–57, §11 and Definitions 42–43 p. 92

import Mathlib
import Definitions.hex_d5.hex_c8.Def_DecCosetMoE_UPO

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-! # Copy protection with correlated challenges

arXiv:2608.18841v2, §5 (Definitions 23–31, pp. 52–57) and §11 (Definitions 42–43 and `CP_Π`,
p. 92).

**Schemes.** A copy-protection scheme `CP = (CopyProtect, Eval)` (Definition 23) has the same shape
as a UPO scheme (`UPOScheme`: `CopyProtect(1^λ, C)` a classical-quantum state, `Eval(ρ, x)` a POVM
with outcome `y`), so the same structure is used. `CP_Π` (p. 92): `CopyProtect(1^λ, C) :=
Obf(1^λ, C)`, with `C` padded to the common size of the supported class, and `Eval` returns the `y`
of `Π.Eval`.

**Classes and samplers (§11, p. 92).** `Circ = {C_k : k ∈ K_λ}` is a keyed circuit class and
`D_Circ` is induced by an efficiently samplable key distribution `D_K` (a QPT sampler `Dk`).
Except for point and compute-and-compare functions, the key and the challenges are sampled
independently, so the challenge samplers take only `1^λ`.

**Trivial adversaries (eqs. (48), (60)).** `A^triv_B` sends the whole protected program (quantum
part and classical part) to `B` and the dummy state `|⊥⟩⟨⊥|` (one qubit `|0⟩`) to `C`;
`A^triv_C` symmetrically; `B, C` are arbitrary QPT algorithms. Receivers of a non-trivial adversary
get `A`'s classical output `y` and their challenge; receivers of a trivial one get the classical
part of the program (the one holding it) or nothing.

**Oracles (§5.1).** Superposition access to `f : X → Y ∪ {⊥}` is the bit oracle
`O(x, j) = bit j of (0 ∥ f(x))` (`⊥ ↦ 1`), with `j` in unary. -/

variable {G : GateSet}

/-- The bit oracle of a partial function: on query `(x, 1^j)` it returns bit `j` of `0 ∥ f(x)`,
or of `1` if `f(x) = ⊥`. -/
def fnOracle (f : Str → Option Str) : Str → Bool := fun q =>
  match f (comp q 0) with
  | some v => (false :: v).getD (comp q 1).length false
  | none => [true].getD (comp q 1).length false

/-- Oracle access to the circuit `C`. -/
def circO (C : BCirc) : Str → Bool := fnOracle fun x => some (C.eval x)

/-- Oracle access to the punctured function `C\x⋆` (eq. (59)): `⊥` at `x⋆`, `C(x)` elsewhere. -/
def puncO (C : BCirc) (xs : Str) : Str → Bool :=
  fnOracle fun x => if x = xs then none else some (C.eval x)

/-- **`CP_Π`** (p. 92): `CopyProtect(1^λ, C) := Obf(1^λ, C)` with `C` padded to the common size
`size λ` of the kit, and `Eval` outputs the `y` of `Π.Eval`. -/
def cpPi (U : UPOScheme) (P : PunctKit) : UPOScheme where
  obfSupp lam C := U.obfSupp lam (P.padTo C (P.size lam))
  obf lam C c := U.obf lam (P.padTo C (P.size lam)) c
  eval := U.eval

/-- The circuits of a keyed class at security parameter `λ`. -/
def KeyedClass.mem (K : KeyedClass) : ℕ → BCirc → Prop := fun lam C => ∃ k ∈ K.keys lam, C = K.circ k

/-- **A copy-protection scheme for `Circ`** (Definition 23, eq. (47)): well formed, QPT, and
correct on the circuits of the class. -/
def IsCP (G : GateSet) (CP : UPOScheme) (supp : ℕ → BCirc → Prop) : Prop := CP.IsUPO G supp

/-- `E` over `C ← D_Circ` (`k ← D_K`, `C = C_k`), `ρ_C ← CopyProtect(1^λ, C)` and the run of `A`
(with oracle `OA C`) on `(1^λ, c)` and the quantum part of `ρ_C`. -/
def cpSplit (CP : UPOScheme) (K : KeyedClass) (Dk : QAlg G) (OA : BCirc → Str → Bool) (A : QAlg G)
    (lam : ℕ) (f : BCirc → Str → BiSt → ℝ) : ℝ :=
  (Dk.outDist noO (unary lam)).exp fun k =>
    ∑ c ∈ CP.obfSupp lam (K.circ k),
      A.runSplit (OA (K.circ k)) (tup [unary lam, c]) (CP.obf lam (K.circ k) c) (f (K.circ k))

/-- The split of a trivial first-stage adversary: `side = true` is `A^triv_B` (program to `B`,
dummy `|0⟩` to `C`), `side = false` is `A^triv_C`. `f C y_B y_C σ` receives the classical inputs of
`B` and `C`. -/
def trivSplit (ρ : QSt) (c : Str) (side : Bool) (f : Str → Str → BiSt → ℝ) : ℝ :=
  if side then f c [] ⟨ρ.n, 1, ρ.mat ⊗ₖ Matrix.single (fun _ => false) (fun _ => false) 1⟩
  else f [] c ⟨1, ρ.n, Matrix.single (fun _ => false) (fun _ => false) 1 ⊗ₖ ρ.mat⟩

/-- `E` over `C ← D_Circ`, `ρ_C ← CopyProtect(1^λ, C)` and the trivial split. -/
def cpSplitTriv (CP : UPOScheme) (K : KeyedClass) (Dk : QAlg G) (side : Bool) (lam : ℕ)
    (f : BCirc → Str → Str → BiSt → ℝ) : ℝ :=
  (Dk.outDist noO (unary lam)).exp fun k =>
    ∑ c ∈ CP.obfSupp lam (K.circ k), trivSplit (CP.obf lam (K.circ k) c) c side (f (K.circ k))

/-! ### Unpredictability-style security (Definitions 24–25, 30) -/

/-- A receiver's POVM for outputting the value `o` on classical input `(1^λ, y, x)`, with oracle
`O`. -/
def recv (D : QAlg G) (O : Str → Bool) (lam : ℕ) (y x o : Str) (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  D.povm O (tup [unary lam, y, x]) n (· = o)

/-- **`Pr[UnpCP_{CP, A, D_Circ, Samp_CP}(1^λ) = 1]`** (p. 52), and its oracular version
**`OraUnpCP`** (§5.1, p. 56) when `ora = true`: `C ← D_Circ`, `ρ_C ← CopyProtect(1^λ, C)` (and, if
`ora`, oracle access to `C` for `A`); `A` splits; `(x_B, x_C) ← Samp_CP(1^λ)`; `B` gets `x_B` (and
oracle `C\x_B`), `C` gets `x_C` (and oracle `C\x_C`); win iff `ỹ_B = C(x_B)` and `ỹ_C = C(x_C)`. -/
def unpCPWin (ora : Bool) (CP : UPOScheme) (K : KeyedClass) (Dk Samp A B C : QAlg G) (lam : ℕ) : ℝ :=
  cpSplit CP K Dk (fun Cc => if ora then circO Cc else noO) A lam fun Cc y σ =>
    (Samp.outDist noO (unary lam)).exp fun xx =>
      jointAcc σ
        (recv B (if ora then puncO Cc (comp xx 0) else noO) lam y (comp xx 0) (Cc.eval (comp xx 0)))
        (recv C (if ora then puncO Cc (comp xx 1) else noO) lam y (comp xx 1) (Cc.eval (comp xx 1)))

/-- The same experiment for a trivial adversary `(A^triv_side, B, C)`. -/
def unpCPWinTriv (ora : Bool) (CP : UPOScheme) (K : KeyedClass) (Dk Samp : QAlg G) (side : Bool)
    (B C : QAlg G) (lam : ℕ) : ℝ :=
  cpSplitTriv CP K Dk side lam fun Cc yB yC σ =>
    (Samp.outDist noO (unary lam)).exp fun xx =>
      jointAcc σ
        (recv B (if ora then puncO Cc (comp xx 0) else noO) lam yB (comp xx 0) (Cc.eval (comp xx 0)))
        (recv C (if ora then puncO Cc (comp xx 1) else noO) lam yC (comp xx 1) (Cc.eval (comp xx 1)))

/-- **Unpredictability-style copy-protection security** (Definition 25, eq. (49)) and its oracular
version (Definition 30, eq. (61)) when `ora = true`: for every QPT triplet there are a trivial
adversary and a negligible function with `Pr[A wins] ≤ Pr[A^triv wins] + negl(λ)`. -/
def UnpCPSecure (G : GateSet) (ora : Bool) (CP : UPOScheme) (K : KeyedClass) (Dk Samp : QAlg G) :
    Prop :=
  ∀ A B C : QAlg G, ∃ (side : Bool) (B' C' : QAlg G),
    NegBound (unpCPWin ora CP K Dk Samp A B C) (unpCPWinTriv ora CP K Dk Samp side B' C')

/-! ### Point functions (Definition 26) and compute-and-compare functions (Definition 27) -/

open Classical in
/-- A builder of point-function circuits `P_y(x) = [x = y]` on `X_λ = {0,1}^{ℓin(λ)}`: well-formed,
of a size depending only on `λ`, computed in deterministic polynomial time. -/
def PointBuilder.Valid (pt : Str → BCirc) (lin : ℕ → ℕ) (sz : ℕ → ℕ) : Prop :=
  (∀ lam (y : Str), y.length = lin lam → (pt y).WF ∧ (pt y).nIn = lin lam ∧ (pt y).size = sz lam ∧
      ∀ x : Str, x.length = lin lam → (pt y).eval x = [decide (x = y)]) ∧
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ y, g y = (pt y).enc

/-- A QPT sampler of a distribution `D_λ` over `X_λ` (all outputs in `{0,1}^{ℓin(λ)}`). -/
def SamplesX (Ds : QAlg G) (lin : ℕ → ℕ) : Prop :=
  ∀ lam, ∀ x ∈ (Ds.outDist noO (unary lam)).support, x.length = lin lam

open Classical in
/-- **`Pr[PFCP_{CP, A, D}(1^λ) = 1]`** (Definition 26, p. 53): `y ← D_λ`, `ρ_y ← CopyProtect(P_y)`;
`A` splits; `b ← {0,1}`; `x ← D_λ` fresh if `b = 0`, `x := y` if `b = 1`; the same `x` to both; win
iff `v̂_B = v̂_C = P_y(x)`. -/
def pfWin (CP : UPOScheme) (pt : Str → BCirc) (Ds A B C : QAlg G) (lam : ℕ) : ℝ :=
  (Ds.outDist noO (unary lam)).exp fun y =>
    ∑ c ∈ CP.obfSupp lam (pt y), A.runSplit noO (tup [unary lam, c]) (CP.obf lam (pt y) c) fun yA σ =>
      ∑ b : Bool, (1 / 2 : ℝ) *
        (if b then (fun g : Str → ℝ => g y) else (Ds.outDist noO (unary lam)).exp) fun x =>
          jointAcc σ (recv B noO lam yA x (bstr (decide (x = y))))
            (recv C noO lam yA x (bstr (decide (x = y))))

open Classical in
/-- The point-function experiment for a trivial adversary. -/
def pfWinTriv (CP : UPOScheme) (pt : Str → BCirc) (Ds : QAlg G) (side : Bool) (B C : QAlg G)
    (lam : ℕ) : ℝ :=
  (Ds.outDist noO (unary lam)).exp fun y =>
    ∑ c ∈ CP.obfSupp lam (pt y), trivSplit (CP.obf lam (pt y) c) c side fun yB yC σ =>
      ∑ b : Bool, (1 / 2 : ℝ) *
        (if b then (fun g : Str → ℝ => g y) else (Ds.outDist noO (unary lam)).exp) fun x =>
          jointAcc σ (recv B noO lam yB x (bstr (decide (x = y))))
            (recv C noO lam yC x (bstr (decide (x = y))))

/-- **The trivial success probability** `p^{PF,D}_triv(λ) = sup_{A^triv ∈ Triv} Pr[PFCP_{A^triv}]`
(eq. (51)): the supremum over both sides and all QPT receivers (a nonempty set of probabilities,
bounded by `1` for a well-formed scheme). -/
def pTrivPF (CP : UPOScheme) (pt : Str → BCirc) (Ds : QAlg G) (lam : ℕ) : ℝ :=
  sSup (Set.range fun t : Bool × QAlg G × QAlg G => pfWinTriv CP pt Ds t.1 t.2.1 t.2.2 lam)

/-- **Identical-challenge point-function security** (Definition 26, eq. (50)): every QPT triplet
wins with probability at most `p^{PF,D}_triv(λ) + negl(λ)`. -/
def PFSecure (G : GateSet) (CP : UPOScheme) (pt : Str → BCirc) (Ds : QAlg G) : Prop :=
  ∀ A B C : QAlg G, NegBound (pfWin CP pt Ds A B C) (pTrivPF CP pt Ds)

/-- The collision probability `cp(D) = Σ_x Pr[D = x]²` (Lemma 8). -/
def collP (d : FDist) : ℝ := d.sum fun _ p => p ^ 2

/-- **A copy-protection scheme for compute-and-compare functions** `CC_{f,y}(x) = [f(x) = y]`
(Definition 27, p. 54), protecting the pair `(f, y)`: as `UPOScheme`, with `CopyProtect(1^λ,
CC_{f,y})` given `(f, y)`. -/
structure CCScheme where
  /-- Classical parts of `CopyProtect(1^λ, CC_{f,y})`. -/
  supp : ℕ → BCirc → Str → Finset Str
  /-- Quantum part for classical part `c`, weighted. -/
  prot : ℕ → BCirc → Str → Str → QSt
  /-- The `Eval` POVM on the quantum part with classical part `c`, input `x`. -/
  eval : (lam : ℕ) → Str → Str → (n : ℕ) → Str →₀ Matrix (Bits n) (Bits n) ℂ

/-- A compute-and-compare copy-protection scheme as a UPO-shaped scheme on a fixed `(f, y)`. -/
def CCScheme.at (S : CCScheme) (y : Str) : UPOScheme where
  obfSupp lam f := S.supp lam f y
  obf lam f c := S.prot lam f y c
  eval := S.eval

open Classical in
/-- **A copy-protection scheme for the compute-and-compare functions** with `f : {0,1}^{ℓin} →
{0,1}^{ℓcc}` (Definition 23 for this class): well formed, QPT (with `CopyProtect` on input
`(1^λ, ⟨f⟩, y)`), and correct: `Pr[Eval(ρ, x) = [f(x) = y]] ≥ 1 − negl(λ)` for all circuits `f` and
`y ∈ {0,1}^{ℓcc}`. -/
def CCScheme.IsCP (G : GateSet) (S : CCScheme) (lin lcc : ℕ → ℕ) : Prop :=
  (∀ y, (S.at y).Valid) ∧
    (∃ (ProtA EvalA : QAlg G) (μ : ℕ → ℝ), Negligible μ ∧
      (∀ lam (f : BCirc) (y : Str) (g : Str → (n : ℕ) → Matrix (Bits n) (Bits n) ℂ),
        (∀ c n, (g c n).PosSemidef ∧ (1 - g c n).PosSemidef) →
        |ProtA.runSplit noO (tup [unary lam, f.enc, y]) QSt.unit
            (fun c σ => reTr (g c σ.n1 * σ.lmat)) -
          ∑ c ∈ S.supp lam f y, reTr (g c (S.prot lam f y c).n * (S.prot lam f y c).mat)| ≤ μ lam) ∧
      ∀ lam c x n o, EvalA.povm noO (tup [unary lam, c, x]) n (· = o) = (S.eval lam c x n) o) ∧
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam (f : BCirc) (y : Str), allCircs lin lcc lam f →
      y.length = lcc lam → ∀ x : Str, x.length = lin lam →
        1 - μ lam ≤ ∑ c ∈ S.supp lam f y, reTr ((S.eval lam c x (S.prot lam f y c).n)
          [decide (f.eval x = y)] * (S.prot lam f y c).mat)

open Classical in
/-- The conditional distribution of `Y` given `F = f` for a sampler of pairs `(⟨f⟩, y)`. -/
def condY (d : FDist) (f : BCirc) : FDist :=
  ∑ ω ∈ d.support.filter (fun ω => comp ω 0 = f.enc),
    Finsupp.single (comp ω 1) (d ω / ∑ ω' ∈ d.support.filter (fun ω' => comp ω' 0 = f.enc), d ω')

open Classical in
/-- **`Pr[win]` in the identical-challenge compute-and-compare experiment** (Definition 27,
pp. 54–55): `(f, y) ← Samp(1^λ)`; `ρ ← CopyProtect(CC_{f,y})`; `A` splits; `b ← {0,1}`; `z` fresh
from the conditional distribution of `Y` given `F = f` if `b = 0`, `z := y` if `b = 1`;
`x ← Q_{f,z}`; the same `x` to both; win iff both output `CC_{f,y}(x)`. -/
def ccWin (S : CCScheme) (Samp : QAlg G) (Q : BCirc → Str → FDist) (A B C : QAlg G) (lam : ℕ) :
    ℝ :=
  (Samp.outDist noO (unary lam)).exp fun fy =>
    ∑ c ∈ S.supp lam (decBCd (comp fy 0)) (comp fy 1),
      A.runSplit noO (tup [unary lam, c]) (S.prot lam (decBCd (comp fy 0)) (comp fy 1) c) fun yA σ =>
        ∑ b : Bool, (1 / 2 : ℝ) *
          (if b then (fun g : Str → ℝ => g (comp fy 1))
            else (condY (Samp.outDist noO (unary lam)) (decBCd (comp fy 0))).exp) fun z =>
            (Q (decBCd (comp fy 0)) z).exp fun x =>
              jointAcc σ
                (recv B noO lam yA x (bstr (decide ((decBCd (comp fy 0)).eval x = comp fy 1))))
                (recv C noO lam yA x (bstr (decide ((decBCd (comp fy 0)).eval x = comp fy 1))))

open Classical in
/-- The compute-and-compare experiment for a trivial adversary. -/
def ccWinTriv (S : CCScheme) (Samp : QAlg G) (Q : BCirc → Str → FDist) (side : Bool) (B C : QAlg G)
    (lam : ℕ) : ℝ :=
  (Samp.outDist noO (unary lam)).exp fun fy =>
    ∑ c ∈ S.supp lam (decBCd (comp fy 0)) (comp fy 1),
      trivSplit (S.prot lam (decBCd (comp fy 0)) (comp fy 1) c) c side fun yB yC σ =>
        ∑ b : Bool, (1 / 2 : ℝ) *
          (if b then (fun g : Str → ℝ => g (comp fy 1))
            else (condY (Samp.outDist noO (unary lam)) (decBCd (comp fy 0))).exp) fun z =>
            (Q (decBCd (comp fy 0)) z).exp fun x =>
              jointAcc σ
                (recv B noO lam yB x (bstr (decide ((decBCd (comp fy 0)).eval x = comp fy 1))))
                (recv C noO lam yC x (bstr (decide ((decBCd (comp fy 0)).eval x = comp fy 1))))

/-- `p^{CC,Samp}_triv(λ)`: the supremum over trivial adversaries (Definition 27). -/
def pTrivCC (S : CCScheme) (Samp : QAlg G) (Q : BCirc → Str → FDist) (lam : ℕ) : ℝ :=
  sSup (Set.range fun t : Bool × QAlg G × QAlg G => ccWinTriv S Samp Q t.1 t.2.1 t.2.2 lam)

/-- **Identical-challenge compute-and-compare copy-protection security** (Definition 27). -/
def CCSecure (G : GateSet) (S : CCScheme) (Samp : QAlg G) (Q : BCirc → Str → FDist) : Prop :=
  ∀ A B C : QAlg G, NegBound (ccWin S Samp Q A B C) (pTrivCC S Samp Q)

/-! ### Pseudorandomness-style security (Definitions 28–29, 31) -/

open Classical in
/-- **A correlated pseudorandomness-style challenge sampler with `κ`-entropic marginals**
(Definition 28, p. 55): a QPT `Samp(1^λ)` outputting `(x_B, x_C, b_B, b_C)` (a 4-tuple, bits as
one-bit strings, points in `X_λ`) such that eq. (56): conditioned on every value of `(x_B, x_C)`,
each `b_X` is uniform; and `H̃∞(x_X) ≥ κ(λ)`. -/
def PRSampler (Samp : QAlg G) (lin : ℕ → ℕ) (κ : ℕ → ℝ) : Prop :=
  ∀ lam, let d := Samp.outDist noO (unary lam)
    (∀ ω ∈ d.support, ∃ l : List Str, untuple ω = some l ∧ l.length = 4 ∧
      (comp ω 0).length = lin lam ∧ (comp ω 1).length = lin lam ∧
      (comp ω 2 = bstr false ∨ comp ω 2 = bstr true) ∧ (comp ω 3 = bstr false ∨ comp ω 3 = bstr true)) ∧
    (∀ (p : Str) (X : Fin 2) (a : Bool),
      ∑ ω ∈ d.support.filter (fun ω => tup [comp ω 0, comp ω 1] = p ∧
          comp ω (2 + X.val) = bstr a), d ω =
        (1 / 2) * ∑ ω ∈ d.support.filter (fun ω => tup [comp ω 0, comp ω 1] = p), d ω) ∧
    κ lam ≤ avgMinEnt d (fun ω => comp ω 0) (fun _ => []) ∧
    κ lam ≤ avgMinEnt d (fun ω => comp ω 1) (fun _ => [])

open Classical in
/-- The challenge values of eq. (57): `z_B = C(x_B)` if `b_B = 0` and `y_B` otherwise;
`z_C = z_B` if `x_C = x_B`, else `C(x_C)` if `b_C = 0` and `y_C` otherwise. -/
def zVals (C : BCirc) (xB xC : Str) (bB bC : Bool) (yB yC : Str) : Str × Str :=
  let zB := if bB then yB else C.eval xB
  (zB, if xC = xB then zB else if bC then yC else C.eval xC)

/-- **`Pr[PRCP = 1]`** (Definition 28, p. 55) and its oracular version **`OraPRCP`** (§5.1, p. 57)
when `ora = true`: `C ← D_Circ`, `ρ_C ← CopyProtect(C)` (oracle `C` for `A` if `ora`); `A` splits;
`(x_B, x_C, b_B, b_C) ← Samp(1^λ)`, independent uniform `y_B, y_C ∈ Y_λ`; `z_B, z_C` by eq. (57);
`B` gets `(x_B, z_B)` (oracle `C\x_B`), `C` gets `(x_C, z_C)` (oracle `C\x_C`); win iff
`b̃_B = b_B` and `b̃_C = b_C`. -/
def prCPWin (ora : Bool) (CP : UPOScheme) (K : KeyedClass) (Dk Samp A B C : QAlg G) (lam : ℕ) : ℝ :=
  cpSplit CP K Dk (fun Cc => if ora then circO Cc else noO) A lam fun Cc y σ =>
    (Samp.outDist noO (unary lam)).exp fun ω =>
      (unifBits (K.lout lam)).exp fun yB => (unifBits (K.lout lam)).exp fun yC =>
        let bB := comp ω 2 = bstr true
        let bC := comp ω 3 = bstr true
        let z := zVals Cc (comp ω 0) (comp ω 1) bB bC yB yC
        jointAcc σ
          (fun n => B.povm (if ora then puncO Cc (comp ω 0) else noO)
            (tup [unary lam, y, comp ω 0, z.1]) n (· = bstr bB))
          (fun n => C.povm (if ora then puncO Cc (comp ω 1) else noO)
            (tup [unary lam, y, comp ω 1, z.2]) n (· = bstr bC))

/-- **Pseudorandomness-style copy-protection security** (Definition 29, eq. (58)) and its
oracular version (Definition 31, eq. (62)) when `ora = true`: every QPT triplet wins with
probability at most `1/2 + negl(λ)`. -/
def PRCPSecure (G : GateSet) (ora : Bool) (CP : UPOScheme) (K : KeyedClass) (Dk Samp : QAlg G) :
    Prop :=
  ∀ A B C : QAlg G, NegBound (prCPWin ora CP K Dk Samp A B C) fun _ => 1 / 2

/-! ### Samplers with identical challenges -/

/-- `Samp_IDD`: `x ← D_λ`, output `(x_B, x_C) = (x, x)` (p. 96), given a sampler of `D`. A QPT
algorithm with this output distribution. -/
def IsSampIDD (Samp Ds : QAlg G) : Prop :=
  ∀ lam, Samp.outDist noO (unary lam) = diagDist (fun l => Ds.outDist noO (unary l)) lam

/-- `Samp^{pr}_{IDD}`: `x ← D_λ`, `b ← {0,1}`, output `(x, x, b, b)` (eq. (123)). -/
def IsSampPrIDD (Samp Ds : QAlg G) : Prop :=
  ∀ lam, Samp.outDist noO (unary lam) =
    (Ds.outDist noO (unary lam)).sum fun x p =>
      ∑ b : Bool, Finsupp.single (tup [x, x, bstr b, bstr b]) (p / 2)

/-! ### Puncturability of the class (Definitions 42–43) -/

/-- A two-point puncturing algorithm `Puncture(C, S)` (eq. (105)): `C\S(x) = 0^{ℓout}` for
`x ∈ S`, `C(x)` otherwise, padded to a size depending only on `λ`, deterministic polynomial-time
(`S` given as a list of at most two points). -/
def PunctAlg.Valid (punct : BCirc → List Str → BCirc) (K : KeyedClass) (sz : ℕ → ℕ) : Prop :=
  (∀ lam, ∀ k ∈ K.keys lam, ∀ S : List Str, S.length ≤ 2 →
      (punct (K.circ k) S).WF ∧ (punct (K.circ k) S).nIn = K.lin lam ∧
      (punct (K.circ k) S).size = sz lam ∧
      ∀ x : Str, x.length = K.lin lam →
        (punct (K.circ k) S).eval x = if x ∈ S then List.replicate (K.lout lam) false
          else (K.circ k).eval x) ∧
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ C S, g (tup (C.enc :: S)) = (punct C S).enc

open Classical in
/-- **Two-point unpredictability-style puncturability** (Definition 42, eq. (106), p. 92) of the
class w.r.t. `(D_Circ, Samp_CP)` via `punct`: for every QPT `D`,
`Pr[ỹ_B = C(x_B) ∨ ỹ_C = C(x_C) : … , (ỹ_B, ỹ_C) ← D(C\S, x_B, x_C)] ≤ 1 − (1 − 2^{−m})² + negl`
with `m = ℓout`. -/
def UnpPuncturable (G : GateSet) (K : KeyedClass) (Dk Samp : QAlg G)
    (punct : BCirc → List Str → BCirc) (sz : ℕ → ℕ) : Prop :=
  PunctAlg.Valid punct K sz ∧
    ∀ D : QAlg G, NegBound
      (fun lam => (Dk.outDist noO (unary lam)).exp fun k =>
        (Samp.outDist noO (unary lam)).exp fun xx =>
          D.expect noO (tup [unary lam, (punct (K.circ k) [comp xx 0, comp xx 1]).enc,
            comp xx 0, comp xx 1])
            (fun o => if comp o 0 = (K.circ k).eval (comp xx 0) ∨
              comp o 1 = (K.circ k).eval (comp xx 1) then 1 else 0))
      (fun lam => 1 - (1 - 1 / (2 : ℝ) ^ K.lout lam) ^ 2)

open Classical in
/-- **Two-point pseudorandomness-style puncturability** (Definition 43, eqs. (107)–(108)) w.r.t.
`(D_Circ, Samp_PRCP)` via `punct`: the ensembles `(C\S, x_B, x_C, b_B, b_C, C(x_B), C(x_C))` and
`(C\S, x_B, x_C, b_B, b_C, U_{x_B}, U_{x_C})` (one independent uniform `U_x ∈ Y_λ` per distinct
point of `S`) are computationally indistinguishable. -/
def PRPuncturable (G : GateSet) (K : KeyedClass) (Dk Samp : QAlg G)
    (punct : BCirc → List Str → BCirc) (sz : ℕ → ℕ) : Prop :=
  PunctAlg.Valid punct K sz ∧
    ∀ D : QAlg G, IsNegl fun lam =>
      (Dk.outDist noO (unary lam)).exp (fun k => (Samp.outDist noO (unary lam)).exp fun ω =>
        D.expect noO (tup [unary lam, (punct (K.circ k) [comp ω 0, comp ω 1]).enc, comp ω 0, comp ω 1,
          comp ω 2, comp ω 3, (K.circ k).eval (comp ω 0), (K.circ k).eval (comp ω 1)])
          (fun o => if o = bstr true then 1 else 0)) -
      (Dk.outDist noO (unary lam)).exp (fun k => (Samp.outDist noO (unary lam)).exp fun ω =>
        (unifBits (K.lout lam)).exp fun U1 => (unifBits (K.lout lam)).exp fun U2 =>
          D.expect noO (tup [unary lam, (punct (K.circ k) [comp ω 0, comp ω 1]).enc, comp ω 0,
            comp ω 1, comp ω 2, comp ω 3, U1, if comp ω 1 = comp ω 0 then U1 else U2])
            (fun o => if o = bstr true then 1 else 0))

/-- The UPO kit's generalized puncturing is Definition 42's puncturing followed by programming
`μ_B(x_B)` and, if `x_C ≠ x_B`, `μ_C(x_C)` with Bob priority (p. 92). -/
def KitFromPunct (P : PunctKit) (punct : BCirc → List Str → BCirc) : Prop :=
  ∀ C xB xC μB μC, P.gp C xB xC μB μC = P.prog (punct C [xB, xC]) xB (μB.eval xB) xC (μC.eval xC)

/-- `Samp'` is the correlated UPO sampler induced by a pseudorandomness-style sampler `Samp`:
`z_aux = w_B = w_C = ⊥` and `(x_B, x_C, b_B, b_C)` from `Samp` (Theorem 30). -/
def InducedCorrSampler (Samp' Samp : QAlg G) : Prop :=
  ∀ lam, Samp'.outDist noO (unary lam) = (Samp.outDist noO (unary lam)).sum fun ω p =>
    Finsupp.single (tup [[], comp ω 0, comp ω 1, comp ω 2, comp ω 3, [], []]) p

/-- The joint distribution `D_X` of the challenge pair induced by a sampler (p. 95). -/
def jointDX (Samp : QAlg G) : ℕ → FDist := fun lam => Samp.outDist noO (unary lam)

end DecCosetMoE


