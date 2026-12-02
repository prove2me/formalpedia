-- Prove2me | Definitions.hex_19.hex_3d.Def_OAIQ539Nsv001
-- name    : OAIQ539Nsv001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T09:39:49.247799+00:00
-- url     : https://prove2.me/theorems/193dbeeb-86c2-5054-80f1-72ddea6b004a
-- title:
--   Definitions bundle OAIQ539Nsv001 of the split of OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.VelocityDetection.main_result`, carved from OpenAI's openai/math development (OpenAI, *Velocity-Field Detection of Computation in Forced Navier-Stokes Flows*, OpenAI Math Release, September 27, 2026, result family 376, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 175 declarations of OpenAI's Lean: 36 definitions, 1 inductive type or structure, 11 instances and 127 theorems. The definitions and types are `OAI.VelocityDetection.Cutoff.polynomialD`, `OAI.VelocityDetection.Cutoff.polynomialDD`, `OAI.VelocityDetection.Cylinder.div`, `OAI.VelocityDetection.Effective.Ball.Certifies`, `OAI.VelocityDetection.Effective.Ball.Converges`, `OAI.VelocityDetection.Effective.Expr.Valid`, `OAI.VelocityDetection.Effective.MachineRecipe.Good`, `OAI.VelocityDetection.Effective.axis`, `OAI.VelocityDetection.Effective.latticeIndex`, `OAI.VelocityDetection.Effective.shifted`, `OAI.VelocityDetection.History.Fits`, `OAI.VelocityDetection.History.Halts`, `OAI.VelocityDetection.History.activeOf`, `OAI.VelocityDetection.History.next`, `OAI.VelocityDetection.History.orbit`, `OAI.VelocityDetection.History.toBox`, `OAI.VelocityDetection.HistoryRouting.D`, `OAI.VelocityDetection.HistoryRouting.K`, `OAI.VelocityDetection.HistoryRouting.sign`, `OAI.VelocityDetection.MachineHistory.initialExponent`, `OAI.VelocityDetection.Prelude.embed`, `OAI.VelocityDetection.Stacks.next`, `OAI.VelocityDetection.Stacks.optionStep`, `OAI.VelocityDetection.Stacks.orbit`, `OAI.VelocityDetection.Stacks.undo`, `OAI.VelocityDetection.TapeCodes.config`, `OAI.VelocityDetection.TapeCodes.initial`, `OAI.VelocityDetection.TapeCodes.partialStep`, `OAI.VelocityDetection.TorusClass.L2Space`, `OAI.VelocityDetection.TorusClass.PressureH1`, `OAI.VelocityDetection.TorusClass.lap`, `OAI.VelocityDetection.TranslationGates.moment`, `OAI.VelocityDetection.UniformDerivatives.Positive`, `OAI.VelocityDetection.WeakVolterra.dampBound`, `OAI.VelocityDetection.WeakVolterra.dampKernel`, `OAI.circleMeasurableSpace`, `OAI.starSubalgebraCommCStarAlgebra`.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `NavierStokes_VelocityDetection_ChartExpressions`, `NavierStokes_VelocityDetection_Cutoff`, `NavierStokes_VelocityDetection_Cylinder`, `NavierStokes_VelocityDetection_CylinderMeasure`, `NavierStokes_VelocityDetection_ExpressionAlgebra`, `NavierStokes_VelocityDetection_ForceExpressions`, `NavierStokes_VelocityDetection_GateBounds`, `NavierStokes_VelocityDetection_History`, `NavierStokes_VelocityDetection_HistoryRouting`, `NavierStokes_VelocityDetection_HistoryToBox`, `NavierStokes_VelocityDetection_MachineHistory`, `NavierStokes_VelocityDetection_Prelude`, `NavierStokes_VelocityDetection_SmoothExpressions`, `NavierStokes_VelocityDetection_Stacks`, `NavierStokes_VelocityDetection_StacksLookup`, `NavierStokes_VelocityDetection_StacksOptionStep`, `NavierStokes_VelocityDetection_TapeCodes`, `NavierStokes_VelocityDetection_TorusClass`, `NavierStokes_VelocityDetection_TorusClassContinuousOnEnergy`, `NavierStokes_VelocityDetection_UniformDerivatives`, `NavierStokes_VelocityDetection_WeakVolterra`.
--
--   **Imports.** It imports the published bundles `Def_NavierStokesVelocity` and `Def_VelocityDetectionPrograms`.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ539Nsv002`.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release, September 27, 2026, https://github.com/openai/math (result family 376; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms

section
-- module Solutions.OAIQ539NSV.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Stacks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Stacks
open scoped BigOperators Topology ContDiff
open Set Function Filter

theorem replace_digit (b y β : ℕ) :
    y - y % b + β = b * (y / b) + β := by
  have h := Nat.div_add_mod y b
  omega

def undo (b : ℕ) (m : Move) (α : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  match m with
  | .right => (p.1 / b, b * p.2 + α)
  | .stay => (p.1, b * (p.2 / b) + α)
  | .left => (b * p.1 + p.2 % b, b * (p.2 / b ^ 2) + α)

theorem left_as_digits (b β x y : ℕ) :
    x % b + b * β + b ^ 2 * (y / b) = x % b + b * (β + b * (y / b)) := by
  ring

theorem left_div (b β x y : ℕ) (hb : 0 < b) :
    (x % b + b * β + b ^ 2 * (y / b)) / b = β + b * (y / b) := by
  rw [left_as_digits, Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt (Nat.mod_lt x hb)]
  omega

theorem left_div_sq (b β x y : ℕ) (hb : 0 < b) (hβ : β < b) :
    (x % b + b * β + b ^ 2 * (y / b)) / b ^ 2 = y / b := by
  calc
    _ = ((x % b + b * β + b ^ 2 * (y / b)) / b) / b := by
      rw [Nat.div_div_eq_div_mul, pow_two]
    _ = y / b := by
      rw [left_div _ _ _ _ hb, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt hβ, zero_add]

theorem left_mod (b β x y : ℕ) :
    (x % b + b * β + b ^ 2 * (y / b)) % b = x % b := by
  rw [left_as_digits, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem undo_update (b β x y : ℕ) (hb : 0 < b) (hβ : β < b) (m : Move) :
    undo b m (y % b) (update b m β x y) = (x, y) := by
  cases m with
  | right =>
    simp only [undo, update]
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hβ, add_zero, Nat.div_add_mod]
  | stay =>
    simp only [undo, update, replace_digit]
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hβ, add_zero, Nat.div_add_mod]
  | left =>
    simp only [undo, update]
    rw [left_mod, left_div_sq _ _ _ _ hb hβ, Nat.div_add_mod, Nat.div_add_mod]

theorem stacks_eq_of_update_eq {b β x₁ x₂ y₁ y₂ : ℕ}
    (hb : 0 < b) (hβ : β < b) (m : Move) (hread : y₁ % b = y₂ % b)
    (h : update b m β x₁ y₁ = update b m β x₂ y₂) : (x₁, y₁) = (x₂, y₂) := by
  have eq := congrArg (undo b m (y₁ % b)) h
  rw [undo_update _ _ _ _ hb hβ, hread, undo_update _ _ _ _ hb hβ] at eq
  exact eq

theorem packed_lt {b β x B : ℕ} (hβ : β < b) (hx : x < B) :
    b * x + β < b * B := by
  calc
    b * x + β < b * x + b := Nat.add_lt_add_left hβ _
    _ = b * (x + 1) := by ring
    _ ≤ b * B := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hx)

theorem two_digits_lt {b β γ : ℕ} (hβ : β < b) (hγ : γ < b) :
    γ + b * β < b ^ 2 := by
  simpa [pow_two, add_comm] using packed_lt hγ hβ

theorem update_lt {b β x y B : ℕ} (hb : 0 < b) (hβ : β < b)
    (hx : x < B) (hy : y < B) (hB : b ∣ B) (m : Move) :
    (update b m β x y).1 < b * B ∧ (update b m β x y).2 < b * B := by
  have hB_le : B ≤ b * B := by
    simpa using Nat.mul_le_mul_right B (Nat.succ_le_of_lt hb)
  have hxsmall : x / b < b * B :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx hB_le)
  have hysmall : y / b < b * B :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hy hB_le)
  obtain ⟨Q, rfl⟩ := hB
  have hydiv : y / b < Q :=
    (Nat.div_lt_iff_lt_mul hb).2 (by simpa [Nat.mul_comm] using hy)
  cases m with
  | right => exact ⟨packed_lt hβ hx, hysmall⟩
  | stay =>
    refine ⟨lt_of_lt_of_le hx hB_le, ?_⟩
    change y - y % b + β < b * (b * Q)
    rw [replace_digit]
    exact lt_of_lt_of_le (packed_lt hβ hydiv) hB_le
  | left =>
    refine ⟨hxsmall, ?_⟩
    change x % b + b * β + b ^ 2 * (y / b) < b * (b * Q)
    have h := packed_lt (two_digits_lt hβ (Nat.mod_lt x hb)) hydiv
    calc
      x % b + b * β + b ^ 2 * (y / b) = b ^ 2 * (y / b) + (x % b + b * β) := by ring
      _ < b ^ 2 * Q := h
      _ = b * (b * Q) := by ring

theorem address_packed (B i x y : ℕ) :
    address B i x y = 1 + (x + B * (y + B * i)) := by
  unfold address
  ring

@[simp] theorem address_sub_one (B i x y : ℕ) :
    address B i x y - 1 = x + B * (y + B * i) := by
  rw [address_packed, Nat.add_sub_cancel_left]

theorem address_le {B i x y N : ℕ} (hi : i < N) (hx : x < B) (hy : y < B) :
    address B i x y ≤ N * B ^ 2 := by
  have hin : y + B * i < B * N := by simpa [add_comm] using packed_lt hy hi
  have hout : x + B * (y + B * i) < B * (B * N) := by
    simpa [add_comm] using packed_lt hx hin
  rw [address_packed]
  nlinarith

theorem address_decode_x {B i x y : ℕ} (hx : x < B) :
    (address B i x y - 1) % B = x := by
  rw [address_sub_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem address_decode_y {B i x y : ℕ} (hb : 0 < B) (hx : x < B) (hy : y < B) :
    ((address B i x y - 1) / B) % B = y := by
  rw [address_sub_one, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem address_decode_state {B i x y : ℕ} (hb : 0 < B) (hx : x < B) (hy : y < B) :
    (address B i x y - 1) / B ^ 2 = i := by
  calc
    _ = ((address B i x y - 1) / B) / B := by
      rw [Nat.div_div_eq_div_mul, pow_two]
    _ = i := by
      rw [address_sub_one, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx,
        zero_add, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hy, zero_add]

theorem address_injective {B i j x x' y y' : ℕ} (hb : 0 < B)
    (hx : x < B) (hx' : x' < B) (hy : y < B) (hy' : y' < B)
    (h : address B i x y = address B j x' y') : i = j ∧ x = x' ∧ y = y' := by
  have hi := congrArg (fun k => (k - 1) / B ^ 2) h
  have heqx := congrArg (fun k => (k - 1) % B) h
  have heqy := congrArg (fun k => ((k - 1) / B) % B) h
  rw [address_decode_state hb hx hy, address_decode_state hb hx' hy'] at hi
  rw [address_decode_x hx, address_decode_x hx'] at heqx
  rw [address_decode_y hb hx hy, address_decode_y hb hx' hy'] at heqy
  exact ⟨hi, heqx, heqy⟩

theorem capacity_succ (b m n : ℕ) :
    capacity b m (n + 1) = b * capacity b m n := by
  unfold capacity
  rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]

theorem capacity_dvd {b m n : ℕ} (hm : 1 ≤ m) : b ∣ capacity b m n := by
  have h : 1 ≤ m + n := by omega
  exact dvd_pow_self b (by omega : m + n ≠ 0)

end VelocityDetection.Stacks
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_StacksLookup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Stacks
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {N b : ℕ} (hb : 0 < b) (table : Fin N → Fin b → Option (Rule (Fin N) b))

def next (c : Configuration (Fin N)) : Configuration (Fin N) :=
  (lookup hb table c).elim c (fun r => applyRule r c)

def orbit (c₀ : Configuration (Fin N)) : ℕ → Configuration (Fin N)
  | 0 => c₀
  | n + 1 => next hb table (orbit c₀ n)

@[simp] theorem orbit_zero (c₀ : Configuration (Fin N)) : orbit hb table c₀ 0 = c₀ := rfl

@[simp] theorem orbit_succ (c₀ : Configuration (Fin N)) (n : ℕ) :
    orbit hb table c₀ (n + 1) = next hb table (orbit hb table c₀ n) := rfl

end VelocityDetection.Stacks
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_History
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.History
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Stacks
variable {N b : ℕ} (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b))

include hb in

theorem tag_lt (c : Stacks.Configuration (Fin N)) : tag (b := b) c < radix N b := by
  simpa only [tag, radix, Nat.mul_comm N] using
    (Stacks.packed_lt (Nat.mod_lt c.rightStack hb) c.state.isLt)

include hb in

theorem radix_pos (c : Stacks.Configuration (Fin N)) : 0 < radix N b :=
  Nat.mul_pos (Nat.zero_lt_of_lt c.state.isLt) hb

include hb in

theorem recover_tag (r : Rule (Fin N) b) (c : Configuration N) :
    (applyRule r c).history % radix N b = tag (b := b) c.tape := by
  simp only [applyRule, Nat.add_mod, Nat.mul_mod_right, zero_add,
    Nat.mod_eq_of_lt (tag_lt hb c.tape)]

include hb in

theorem recover_history (r : Rule (Fin N) b) (c : Configuration N) :
    (applyRule r c).history / radix N b = c.history := by
  simp only [applyRule, Nat.mul_add_div (radix_pos hb c.tape),
    Nat.div_eq_of_lt (tag_lt hb c.tape), Nat.add_zero]

include hb in

theorem tag_decode_state (c : Stacks.Configuration (Fin N)) :
    tag (b := b) c / b = c.state.val := by
  simp only [tag, Nat.mul_add_div hb, Nat.div_eq_of_lt (Nat.mod_lt c.rightStack hb),
    Nat.add_zero]

theorem tag_decode_read (c : Stacks.Configuration (Fin N)) :
    tag (b := b) c % b = c.rightStack % b := by
  simp only [tag, Nat.add_mod, Nat.mul_mod_right, Nat.mod_mod, zero_add]

theorem applyRule_injective (c d : Configuration N) (r s : Rule (Fin N) b)
    (hr : Stacks.lookup hb table c.tape = some r)
    (hs : Stacks.lookup hb table d.tape = some s)
    (hout : applyRule r c = applyRule s d) : c = d := by
  have htag := congrArg (fun e : Configuration N => e.history % radix N b) hout
  simp only [recover_tag hb] at htag
  have hq : c.tape.state = d.tape.state := by
    apply Fin.ext
    simpa only [tag_decode_state hb] using congrArg (fun z => z / b) htag
  have ha : c.tape.rightStack % b = d.tape.rightStack % b := by
    simpa only [tag_decode_read] using congrArg (fun z => z % b) htag
  have hlookup : Stacks.lookup hb table c.tape = Stacks.lookup hb table d.tape := by
    simp only [Stacks.lookup, hq, ha]
  have hrs : r = s := Option.some.inj (hr.symm.trans (hlookup.trans hs))
  subst s
  have hxy : Stacks.update b r.move r.written c.tape.leftStack c.tape.rightStack =
      Stacks.update b r.move r.written d.tape.leftStack d.tape.rightStack :=
    Prod.ext (congrArg (fun e : Configuration N => e.tape.leftStack) hout)
      (congrArg (fun e : Configuration N => e.tape.rightStack) hout)
  have hst := Stacks.stacks_eq_of_update_eq hb r.written.isLt r.move ha hxy
  have hh := congrArg (fun e : Configuration N => e.history / radix N b) hout
  simp only [recover_history hb] at hh
  cases c with | mk ct ch =>
    cases d with | mk dt dh =>
      cases ct; cases dt
      simp only [Configuration.mk.injEq, Stacks.Configuration.mk.injEq] at *
      exact ⟨⟨hq, congrArg Prod.fst hst, congrArg Prod.snd hst⟩, hh⟩

def next (c : Configuration N) : Configuration N :=
  (Stacks.lookup hb table c.tape).elim c (fun r => applyRule r c)

@[simp] theorem next_tape (c : Configuration N) :
    (next hb table c).tape = Stacks.next hb table c.tape := by
  cases h : Stacks.lookup hb table c.tape <;> simp [next, Stacks.next, h, applyRule]

def orbit (c₀ : Configuration N) : ℕ → Configuration N
  | 0 => c₀
  | n + 1 => next hb table (orbit c₀ n)

@[simp] theorem orbit_zero (c₀ : Configuration N) : orbit hb table c₀ 0 = c₀ := rfl

@[simp] theorem orbit_succ (c₀ : Configuration N) (n : ℕ) :
    orbit hb table c₀ (n + 1) = next hb table (orbit hb table c₀ n) := rfl

@[simp] theorem orbit_tape (c₀ : Configuration N) (n : ℕ) :
    (orbit hb table c₀ n).tape = Stacks.orbit hb table c₀.tape n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit_succ, next_tape, ih, Stacks.orbit_succ]

def Halts (c₀ : Stacks.Configuration (Fin N)) : Prop :=
  ∃ n, Stacks.lookup hb table (Stacks.orbit hb table c₀ n) = none

def Fits (B H : ℕ) (c : Configuration N) : Prop :=
  c.tape.leftStack < B ∧ c.tape.rightStack < B ∧ c.history < H

include hb in

theorem applyRule_fits {B H : ℕ} (hB : b ∣ B) (c : Configuration N)
    (hc : Fits B H c) (r : Rule (Fin N) b) :
    Fits (b * B) (radix N b * H) (applyRule r c) := by
  obtain ⟨hx, hy⟩ := Stacks.update_lt hb r.written.isLt hc.1 hc.2.1 hB r.move
  exact ⟨hx, hy, Stacks.packed_lt (tag_lt hb c.tape) hc.2.2⟩

theorem next_fits {B H : ℕ} (hB : b ∣ B) (c : Configuration N)
    (hc : Fits B H c) : Fits (b * B) (radix N b * H) (next hb table c) := by
  cases h : Stacks.lookup hb table c.tape with
  | none =>
    simp only [next, h, Option.elim_none]
    have hB' : B ≤ b * B := by simpa using Nat.mul_le_mul_right B hb
    have hH : H ≤ radix N b * H := by
      simpa using Nat.mul_le_mul_right H (radix_pos hb c.tape)
    exact ⟨hc.1.trans_le hB', hc.2.1.trans_le hB', hc.2.2.trans_le hH⟩
  | some r =>
    simp only [next, h, Option.elim_some]
    exact applyRule_fits hb hB c hc r

theorem orbit_fits {m : ℕ} (hm : 1 ≤ m) (c₀ : Stacks.Configuration (Fin N))
    (hc₀ : c₀.leftStack < capacity b m 0 ∧ c₀.rightStack < capacity b m 0) (n : ℕ) :
    Fits (capacity b m n) (radix N b ^ n) (orbit hb table ⟨c₀, 0⟩ n) := by
  induction n with
  | zero => exact ⟨hc₀.1, hc₀.2, by simp⟩
  | succ n ih =>
    rw [orbit_succ, capacity_succ, pow_succ']
    exact next_fits hb table (capacity_dvd hm) _ ih

theorem packedState_lt {H : ℕ} {c : Configuration N} (hc : c.history < H) :
    packedState c < N * H := Stacks.packed_lt c.tape.state.isLt hc

theorem packedState_mod (c : Configuration N) : packedState c % N = c.tape.state.val := by
  simp [packedState, Nat.add_mod, Nat.mod_eq_of_lt c.tape.state.isLt]

theorem packedState_div (c : Configuration N) : packedState c / N = c.history := by
  simp only [packedState, Nat.mul_add_div (Nat.zero_lt_of_lt c.tape.state.isLt),
    Nat.div_eq_of_lt c.tape.state.isLt, add_zero]

theorem address_le {B H : ℕ} {c : Configuration N} (hc : Fits B H c) :
    address B c ≤ (N * H) * B ^ 2 :=
  Stacks.address_le (packedState_lt hc.2.2) hc.1 hc.2.1

theorem address_injective {B H : ℕ} (hB : 0 < B) {c d : Configuration N}
    (hc : Fits B H c) (hd : Fits B H d) (h : address B c = address B d) : c = d := by
  obtain ⟨hq, hx, hy⟩ :=
    Stacks.address_injective hB hc.1 hd.1 hc.2.1 hd.2.1 h
  have hs : c.tape.state = d.tape.state := by
    apply Fin.ext
    simpa only [packedState_mod] using congrArg (fun a => a % N) hq
  have hh : c.history = d.history := by
    simpa only [packedState_div] using congrArg (fun a => a / N) hq
  cases c with | mk ct ch =>
    cases d with | mk dt dh =>
      cases ct; cases dt
      simp only [Configuration.mk.injEq, Stacks.Configuration.mk.injEq] at *
      exact ⟨⟨hs, hx, hy⟩, hh⟩

theorem address_count_geometric (m n : ℕ) :
    (N * radix N b ^ n) * capacity b m n ^ 2 =
      (N * capacity b m 0 ^ 2) * (b ^ 2 * radix N b) ^ n := by
  simp only [capacity, Nat.add_zero, pow_add, mul_pow, ← pow_mul]
  ring

theorem config_fits {B H : ℕ} (c : Box N B H) : Fits B H (config c) :=
  ⟨c.2.1.isLt, c.2.2.1.isLt, c.2.2.2.isLt⟩

theorem config_injective {B H : ℕ} : Function.Injective (@config N B H) := by
  intro c d h
  exact Prod.ext (congrArg (fun e : Configuration N => e.tape.state) h)
    (Prod.ext (Fin.ext (congrArg (fun e : Configuration N => e.tape.leftStack) h))
      (Prod.ext (Fin.ext (congrArg (fun e : Configuration N => e.tape.rightStack) h))
        (Fin.ext (congrArg Configuration.history h))))

instance instFintypeActive {B H : ℕ} : Fintype (Active hb table B H) := by
  unfold Active
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

theorem lookup_rule {B H : ℕ} (c : Active hb table B H) :
    Stacks.lookup hb table (config c.val).tape = some (rule hb table c) :=
  (Option.some_get c.property).symm

theorem sourceAddress_injective {B H : ℕ} (hB : 0 < B) :
    Function.Injective (@sourceAddress N b hb table B H) := by
  intro c d h
  exact Subtype.ext (config_injective
    (address_injective hB (config_fits c.val) (config_fits d.val) h))

theorem target_fits {B H : ℕ} (hB : b ∣ B) (c : Active hb table B H) :
    Fits (b * B) (radix N b * H) (target hb table c) :=
  applyRule_fits hb hB _ (config_fits c.val) _

theorem targetAddress_injective {B H : ℕ} (hBpos : 0 < B) (hBdiv : b ∣ B) :
    Function.Injective (@targetAddress N b hb table B H) := by
  intro c d h
  have ht := address_injective (Nat.mul_pos hb hBpos)
    (target_fits hb table hBdiv c) (target_fits hb table hBdiv d) h
  have hc := applyRule_injective hb table _ _ _ _ (lookup_rule hb table c) (lookup_rule hb table d) ht
  exact Subtype.ext (config_injective hc)

theorem sourceAddress_count {B H : ℕ} (c : Active hb table B H) :
    sourceAddress hb table c ≤ (N * H) * B ^ 2 := address_le (config_fits c.val)

theorem targetAddress_count {B H : ℕ} (hB : b ∣ B) (c : Active hb table B H) :
    targetAddress hb table c ≤ (N * (radix N b * H)) * (b * B) ^ 2 :=
  address_le (target_fits hb table hB c)

end VelocityDetection.History
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_UniformDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.UniformDerivatives
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {I E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Positive (f : I → E → F) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∀ a x, ‖iteratedFDeriv ℝ n (f a) x‖ ≤ C

end VelocityDetection.UniformDerivatives
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_GateBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TranslationGates
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open UniformDerivatives

def moment (f : ℝ → ℝ) (s : ℝ) : ℝ := s * f s

@[fun_prop] theorem contDiff_moment {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (moment f) := contDiff_id.mul hf

end VelocityDetection.TranslationGates
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Cylinder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

abbrev div (v : Space → Vect) (x : Space) : ℝ := ∑ i, D i (fun y => v y i) x

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderMeasure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem probability_vertical : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
  constructor
  simp [Real.volume_Ioc]

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TapeCodes
attribute [-instance] _root_.OAI.VelocityDetection.History.instFintypeActive
attribute [-simp] _root_.OAI.VelocityDetection.History.next_tape _root_.OAI.VelocityDetection.History.orbit_tape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TapeCodes
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

omit [NeZero b] in
@[simp] theorem word_nil : word ([] : List (Fin b)) = 0 := rfl

omit [NeZero b] in
@[simp] theorem word_cons (a : Fin b) (w : List (Fin b)) :
    word (a :: w) = a.val + b * word w := rfl

theorem word_extend (w : List (Fin b)) (n : ℕ) :
    word (w ++ List.replicate n default) = word w := by
  simp [word, List.map_append, List.map_replicate]

@[simp] theorem half_mk (w : List (Fin b)) : half (ListBlank.mk w) = word w := rfl

@[simp] theorem half_cons (a : Fin b) (w : ListBlank (Fin b)) :
    half (w.cons a) = a.val + b * half w := by
  induction w using ListBlank.induction_on
  rfl

@[simp] theorem half_mod (w : ListBlank (Fin b)) : half w % b = w.head.val := by
  rw [← ListBlank.cons_head_tail w, half_cons, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt w.head.isLt, ListBlank.head_cons]

@[simp] theorem half_div (w : ListBlank (Fin b)) : half w / b = half w.tail := by
  rw [← ListBlank.cons_head_tail w, half_cons,
    Nat.add_mul_div_left _ _ (NeZero.pos b), Nat.div_eq_of_lt w.head.isLt,
    zero_add, ListBlank.tail_cons]

omit [NeZero N] in
@[simp] theorem tape_read (q : Fin N) (T : Tape (Fin b)) :
    (tape q T).rightStack % b = T.head.val := by
  simp [tape, Tape.right₀, Nat.mod_eq_of_lt T.head.isLt]

def config (c : TM0.Cfg (Fin b) (Fin N)) : Stacks.Configuration (Fin N) := tape c.q c.Tape

def partialStep (M : TM0.Machine (Fin b) (Fin N)) (c : Stacks.Configuration (Fin N)) :
    Option (Stacks.Configuration (Fin N)) :=
  (Stacks.lookup (NeZero.pos b) (table M) c).map (fun r => Stacks.applyRule r c)

def initial (w : List (Fin b)) : Stacks.Configuration (Fin N) := ⟨0, 0, word w⟩

@[simp] theorem config_init (w : List (Fin b)) :
    config (TM0.init w : TM0.Cfg (Fin b) (Fin N)) = initial w := by
  simp [config, TM0.init, tape, Tape.mk₁, Tape.mk₂, initial]

theorem initial_fits (hb : 0 < b) (w : List (Fin b)) :
    (initial (N := N) w).leftStack < capacity b (w.length + 1) 0 ∧
      (initial (N := N) w).rightStack < capacity b (w.length + 1) 0 := by
  refine ⟨pow_pos (NeZero.pos b) _, ?_⟩
  have hword : word w < b ^ w.length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simpa only [word_cons, List.length_cons, pow_succ', add_comm] using
        (Stacks.packed_lt a.isLt ih)
  apply hword.trans_le
  change b ^ w.length ≤ b ^ (w.length + 1 + 0)
  exact Nat.pow_le_pow_right (by omega : 0 < b) (by omega)

end VelocityDetection.TapeCodes
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HistoryRouting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HistoryRouting
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding Stacks
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b))

def K (N b m : ℕ) : ℝ := (N * capacity b (m + 1) 0 ^ 2 : ℕ)

def D (N b : ℕ) : ℝ := (b ^ 2 * History.radix N b : ℕ)

theorem K_nonneg (N b m : ℕ) : 0 ≤ K N b m := by unfold K; positivity

include hN hb in

theorem D_ge_one : 1 ≤ D N b := by
  have h := Nat.mul_pos (pow_pos hb 2) (Nat.mul_pos hN hb)
  change (1 : ℝ) ≤ ((b ^ 2 * (N * b) : ℕ) : ℝ)
  exact_mod_cast h

def sign (c : History.Configuration N) : ℝ :=
  if Stacks.lookup hb table c.tape = none then 1 else -1

@[simp] theorem abs_sign (c : History.Configuration N) : |sign hb table c| = 1 := by
  unfold sign
  split_ifs <;> norm_num

end VelocityDetection.HistoryRouting
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothExpressions
attribute [-instance] _root_.OAI.VelocityDetection.Effective.Expr.instAdd _root_.OAI.VelocityDetection.Effective.Expr.instDiv _root_.OAI.VelocityDetection.Effective.Expr.instInv _root_.OAI.VelocityDetection.Effective.Expr.instMul _root_.OAI.VelocityDetection.Effective.Expr.instNeg _root_.OAI.VelocityDetection.Effective.Expr.instOfNat _root_.OAI.VelocityDetection.Effective.Expr.instSub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective
open Polynomial Set Function Filter
open scoped BigOperators Topology ContDiff

@[fun_prop] theorem contDiff_flat (p : Poly) : ContDiff ℝ ∞ (flat p) :=
  expNegInvGlue.contDiff_polynomial_eval_inv_mul _

@[simp] theorem flat_zero (p : Poly) : flat p 0 = 0 := by simp [flat]

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Polynomial Set Function Filter
open scoped BigOperators Topology ContDiff
variable {n : ℕ}

def Valid (x : Fin n → ℝ) : Expr n → Prop
  | .rat _ => True
  | .var _ => True
  | .add a b => a.Valid x ∧ b.Valid x
  | .neg a => a.Valid x
  | .mul a b => a.Valid x ∧ b.Valid x
  | .inv a => a.Valid x ∧ a.eval x ≠ 0
  | .flat _ a => a.Valid x

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped BigOperators Topology

def Ball.Certifies (b : Ball) (x : ℝ) : Prop :=
  0 ≤ b.radius ∧ |x-(b.center:ℝ)| ≤ (b.radius:ℝ)

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Ball
open Set Filter Function
open scoped Topology

def Converges (a : ℕ → Ball) (x : ℝ) : Prop :=
  Tendsto (fun k => (a k).center.cast) atTop (𝓝 x) ∧
  Tendsto (fun k => (a k).radius.cast) atTop (𝓝 (0:ℝ))

end VelocityDetection.Effective.Ball
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cutoff
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Filter
open scoped Topology ContDiff

def polynomialD (s : ℝ) : ℝ := 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4

def polynomialDD (s : ℝ) : ℝ := 60 * s - 180 * s ^ 2 + 120 * s ^ 3

end VelocityDetection.Cutoff
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_WeakVolterra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.WeakVolterra
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ → ℝ → E →L[ℝ] E)

def dampKernel (σ : ℝ) (s r : ℝ) : E →L[ℝ] E := Real.exp (-σ * s) • K s r

def dampBound (β : ℝ → ℝ) (σ s : ℝ) : ℝ := Real.exp (-σ * s) * β s

end VelocityDetection.WeakVolterra
end

noncomputable section
namespace VelocityDetection.WeakVolterra
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ → ℝ → E →L[ℝ] E)
variable (β : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × ℝ × E => K p.1 p.2.1 p.2.2) (Ioi (0 : ℝ) ×ˢ univ))
variable (hβ : IntegrableOn β (Ioc (0 : ℝ) T))
variable (hβ0 : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ β s)
variable (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, ∀ v : E, ‖K s r v‖ ≤ β s * ‖v‖)

omit [CompleteSpace E] in
include hK in

theorem continuousOn_dampKernel [CompleteSpace E] (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × E => dampKernel K σ p.1 p.2.1 p.2.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).smul hK

include hβ hβ0 in

theorem integrableOn_dampBound {σ : ℝ} (hσ : 0 ≤ σ) :
    IntegrableOn (dampBound β σ) (Ioc (0 : ℝ) T) := by
  apply hβ.mono'
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hβ.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have he : Real.exp (-σ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    simp only [dampBound, Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (hβ0 s hs)]
    exact mul_le_of_le_one_left (hβ0 s hs) he

include hβ0 in

theorem dampBound_nonneg (σ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) :
    0 ≤ dampBound β σ s := mul_nonneg (Real.exp_pos _).le (hβ0 s hs)

omit [CompleteSpace E] in
include hbound in

theorem norm_dampKernel_le [CompleteSpace E] (σ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) (r : ℝ) (v : E) :
    ‖dampKernel K σ s r v‖ ≤ dampBound β σ s * ‖v‖ := by
  simp only [dampKernel, smul_apply, norm_smul,
    Real.norm_eq_abs, Real.abs_exp, dampBound, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound s hs r v) (Real.exp_pos _).le

include hβ hβ0 in

theorem tendsto_integral_dampBound :
    Tendsto (fun n : ℕ => ∫ s in Ioc (0 : ℝ) T, dampBound β (n : ℝ) s) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc (0 : ℝ) T))
      (f := fun _ => (0 : ℝ)) β
      (fun n => (integrableOn_dampBound β hβ hβ0 (Nat.cast_nonneg n)).aestronglyMeasurable) hβ
  simp only [integral_zero] at hh
  apply hh
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have he : Real.exp (-(n : ℝ) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hs.1.le))
    simp only [dampBound, Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (hβ0 s hs)]
    exact mul_le_of_le_one_left (hβ0 s hs) he
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.atTop_mul_const hs.1 (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [dampBound, neg_mul, zero_mul, Function.comp_def] using he.mul_const (β s)

end VelocityDetection.WeakVolterra
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HistoryToBox
attribute [-simp] _root_.OAI.VelocityDetection.HistoryRouting.abs_sign
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.History
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Set Function
open Stacks

def toBox {N B H : ℕ} (c : Configuration N) (hc : Fits B H c) : Box N B H :=
  (c.tape.state, ⟨c.tape.leftStack, hc.1⟩, ⟨c.tape.rightStack, hc.2.1⟩,
    ⟨c.history, hc.2.2⟩)

@[simp] theorem config_toBox {N B H : ℕ} (c : Configuration N) (hc : Fits B H c) :
    config (toBox c hc) = c := by cases c; rfl

end VelocityDetection.History
end

noncomputable section
namespace VelocityDetection.History
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Set Function
open Stacks
variable {N b : ℕ} (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b))

def activeOf {B H : ℕ} (c : Configuration N) (hc : Fits B H c)
    (h : (Stacks.lookup hb table c.tape).isNone = false) : Active hb table B H :=
  ⟨toBox c hc, by simpa using h⟩

@[simp] theorem config_activeOf {B H : ℕ} (c : Configuration N) (hc : Fits B H c)
    (h : (Stacks.lookup hb table c.tape).isNone = false) :
    config (activeOf hb table c hc h).val = c := config_toBox c hc

theorem target_activeOf {B H : ℕ} (c : Configuration N) (hc : Fits B H c)
    (h : (Stacks.lookup hb table c.tape).isNone = false) :
    target hb table (activeOf hb table c hc h) = next hb table c := by
  have hr := lookup_rule hb table (activeOf hb table c hc h)
  simp only [config_activeOf] at hr
  simp only [target, config_activeOf, next, hr, Option.elim_some]

end VelocityDetection.History
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Prelude
attribute [-simp] _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.HistoryRouting.abs_sign _root_.OAI.VelocityDetection.TapeCodes.config_init _root_.OAI.VelocityDetection.TapeCodes.tape_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Prelude
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Stacks
variable {N b : ℕ} (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (q₀ : Fin N)

def embed (c : Configuration (Fin N)) : Configuration (Fin (N + 1)) :=
  ⟨c.state.castSucc, c.leftStack, c.rightStack⟩

@[simp] theorem table_cast (q : Fin N) (a : Fin b) :
    table' table q₀ q.castSucc a = (table q a).map rule := by simp [table']

@[simp] theorem table_last (a : Fin b) :
    table' table q₀ (Fin.last N) a = some ⟨q₀.castSucc, a, .stay⟩ := by simp [table']

@[simp] theorem applyRule_embed (r : Rule (Fin N) b) (c : Configuration (Fin N)) :
    applyRule (rule r) (embed c) = embed (applyRule r c) := rfl

end VelocityDetection.Prelude
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_StacksOptionStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Stacks
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {N b : ℕ} (hb : 0 < b) (table : Fin N → Fin b → Option (Rule (Fin N) b))

def optionStep (c : Configuration (Fin N)) : Option (Configuration (Fin N)) :=
  (lookup hb table c).map (fun r => applyRule r c)

end VelocityDetection.Stacks
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineHistory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineHistory
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

def initialExponent (w : List (Fin b)) : ℕ := w.length + 1

@[simp] theorem exponent_pos {b : ℕ} [NeZero b] (w : List (Fin b)) :
    1 ≤ initialExponent w := by
  simp [initialExponent]

theorem initial_fits (hb : 0 < b) (w : List (Fin b)) :
    (initial (N := N) w).leftStack < capacity b (initialExponent w) 0 ∧
      (initial (N := N) w).rightStack < capacity b (initialExponent w) 0 :=
  TapeCodes.initial_fits (N := N) hb w

end VelocityDetection.MachineHistory
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ExpressionAlgebra
attribute [-simp] _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.History.config_toBox _root_.OAI.VelocityDetection.Prelude.applyRule_embed _root_.OAI.VelocityDetection.Prelude.table_cast _root_.OAI.VelocityDetection.Prelude.table_last
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Function Filter
open scoped Topology BigOperators
variable {n m : ℕ}

@[simp] theorem eval_add (a b : Expr n) (x) : (a+b).eval x = a.eval x+b.eval x := rfl

@[simp] theorem eval_neg (a : Expr n) (x) : (-a).eval x = -a.eval x := rfl

@[simp] theorem eval_sub (a b : Expr n) (x) : (a-b).eval x = a.eval x-b.eval x := rfl

@[simp] theorem eval_mul (a b : Expr n) (x) : (a*b).eval x = a.eval x*b.eval x := rfl

@[simp] theorem eval_inv (a : Expr n) (x) : (a⁻¹).eval x = (a.eval x)⁻¹ := rfl

@[simp] theorem eval_div (a b : Expr n) (x) : (a/b).eval x = a.eval x/b.eval x := rfl

@[simp] theorem eval_rat (q : ℚ) (x : Fin n → ℝ) : (rat q).eval x = q := rfl

@[simp] theorem eval_var (i : Fin n) (x) : (var i).eval x = x i := rfl

@[simp] theorem eval_nat (k : ℕ) (x : Fin n → ℝ) : (OfNat.ofNat k : Expr n).eval x = k := by
  change ((k:ℚ):ℝ) = k
  simp

@[simp] theorem valid_add (a b : Expr n) (x) : (a+b).Valid x ↔ a.Valid x ∧ b.Valid x := Iff.rfl

@[simp] theorem valid_neg (a : Expr n) (x) : (-a).Valid x ↔ a.Valid x := Iff.rfl

@[simp] theorem valid_sub (a b : Expr n) (x) : (a-b).Valid x ↔ a.Valid x ∧ b.Valid x := Iff.rfl

@[simp] theorem valid_mul (a b : Expr n) (x) : (a*b).Valid x ↔ a.Valid x ∧ b.Valid x := Iff.rfl

@[simp] theorem valid_inv (a : Expr n) (x) : a⁻¹.Valid x ↔ a.Valid x ∧ a.eval x ≠ 0 := Iff.rfl

@[simp] theorem valid_div (a b : Expr n) (x) : (a/b).Valid x ↔ a.Valid x ∧ b.Valid x ∧ b.eval x ≠ 0 := Iff.rfl

@[simp] theorem valid_rat (q : ℚ) (x : Fin n → ℝ) : (rat q).Valid x := trivial

@[simp] theorem valid_var (i : Fin n) (x) : (var i).Valid x := trivial

@[simp] theorem valid_nat (k : ℕ) (x : Fin n → ℝ) : (OfNat.ofNat k : Expr n).Valid x := trivial

@[simp] theorem eval_lit0 (x : Fin n → ℝ) : (0 : Expr n).eval x = 0 := by change ((0:ℚ):ℝ) = 0; norm_num

@[simp] theorem valid_lit0 (x : Fin n → ℝ) : (0 : Expr n).Valid x := trivial

@[simp] theorem eval_lit1 (x : Fin n → ℝ) : (1 : Expr n).eval x = 1 := by change ((1:ℚ):ℝ) = 1; norm_num

@[simp] theorem valid_lit1 (x : Fin n → ℝ) : (1 : Expr n).Valid x := trivial

@[simp] theorem eval_lit2 (x : Fin n → ℝ) : (2 : Expr n).eval x = 2 := rfl

@[simp] theorem valid_lit2 (x : Fin n → ℝ) : (2 : Expr n).Valid x := trivial

@[simp] theorem eval_lit3 (x : Fin n → ℝ) : (3 : Expr n).eval x = 3 := rfl

@[simp] theorem valid_lit3 (x : Fin n → ℝ) : (3 : Expr n).Valid x := trivial

@[simp] theorem eval_lit8 (x : Fin n → ℝ) : (8 : Expr n).eval x = 8 := rfl

@[simp] theorem valid_lit8 (x : Fin n → ℝ) : (8 : Expr n).Valid x := trivial

@[simp] theorem eval_lit16 (x : Fin n → ℝ) : (16 : Expr n).eval x = 16 := rfl

@[simp] theorem valid_lit16 (x : Fin n → ℝ) : (16 : Expr n).Valid x := trivial

@[simp] theorem eval_lit1024 (x : Fin n → ℝ) : (1024 : Expr n).eval x = 1024 := rfl

@[simp] theorem valid_lit1024 (x : Fin n → ℝ) : (1024 : Expr n).Valid x := trivial

@[simp] theorem eval_lit3000 (x : Fin n → ℝ) : (3000 : Expr n).eval x = 3000 := rfl

@[simp] theorem valid_lit3000 (x : Fin n → ℝ) : (3000 : Expr n).Valid x := trivial

@[simp] theorem eval_subst (e : Expr m) (v : Fin m → Expr n) (x) :
    (e.subst v).eval x = e.eval (fun i => (v i).eval x) := by
  induction e <;> simp_all [subst,eval]

@[simp] theorem eval_sumList (es : List (Expr n)) (x) :
    (sumList es).eval x = (es.map (fun e => e.eval x)).sum := by
  induction es with
  | nil => simp [sumList]
  | cons e es ih => simp [sumList,ih]

@[simp] theorem eval_sumFin (k : ℕ) (f : Fin k → Expr n) (x) :
    (sumFin k f).eval x = ∑ i : Fin k, (f i).eval x := by
  simp [sumFin,List.map_ofFn,List.sum_ofFn]

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective.Recipe
open Set Function Filter
open scoped Topology BigOperators
open _root_.OAI.VelocityDetection.Effective.Expr
variable {n : ℕ}

@[simp] theorem eval_glue (a : Expr n) (x) : (glue a).eval x = expNegInvGlue (a.eval x) := by
  simp [glue,Expr.eval,Effective.flat,poly]

@[simp] theorem valid_glue (a : Expr n) (x) : (glue a).Valid x ↔ a.Valid x := Iff.rfl

@[simp] theorem eval_step (a : Expr n) (x) :
    (step a).eval x = SmoothProfiles.step (a.eval x) := by
  simp [step,Real.smoothTransition,SmoothProfiles.step]

end VelocityDetection.Effective.Recipe
end

noncomputable section
namespace VelocityDetection.Effective.ArrayRecipe
open Set Function
open scoped BigOperators Topology
open _root_.OAI.VelocityDetection.Effective.Expr Stacks
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (m : ℕ)

@[simp] theorem eval_sign (c : History.Configuration N) :
    (sign hb table c : ℝ) = HistoryRouting.sign hb table c := by
  unfold sign HistoryRouting.sign
  cases h : lookup hb table c.tape <;> simp

end VelocityDetection.Effective.ArrayRecipe
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartExpressions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective
open Set Function
open scoped Topology BigOperators
open VelocityDetection.Effective.Expr ArrayRecipe

def latticeIndex (R : ℕ) (j : Fin (2*R+1) × Fin (2*R+1)) : Fin 2 → ℤ :=
  ![(j.1:ℕ)-(R:ℤ),(j.2:ℕ)-(R:ℤ)]

def shifted (x : Fin 5 → ℝ) (k : Fin 2 → ℤ) : Fin 5 → ℝ :=
  ![x 0,x 1,x 2-k 0,x 3-k 1,x 4]

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe

def axis (j : Fin 3) : Fin 5 := ![1,2,3] j

@[simp] theorem axis_ne_zero (j : Fin 3) : axis j ≠ 0 := by fin_cases j <;> decide

@[simp] theorem update_axis_zero (x : Fin 5 → ℝ) (j : Fin 3) (s : ℝ) :
    update x (axis j) s 0 = x 0 := by rw [update_of_ne (Ne.symm (axis_ne_zero j))]

end VelocityDetection.Effective
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TorusClass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TorusClass
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

@[simp] theorem measure_univ : measure univ = 1 := by
  simp [measure, Real.volume_Icc_pi]

instance instIsProbabilityMeasureSpaceMeasure : IsProbabilityMeasure measure := ⟨measure_univ⟩

abbrev lap (f : Space → ℝ) (x : Space) : ℝ := ∑ i, D i (D i f) x

structure PressureH1 (q : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 q
  per : periodic q
  square_integrable : MemLp q 2 measure
  derivative_square_integrable : ∀ k, MemLp (D k q) 2 measure

end VelocityDetection.TorusClass
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TorusClassContinuousOnEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TorusClass
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

abbrev L2Space := Lp ℝ 2 measure

end VelocityDetection.TorusClass
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ForceExpressions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Set Filter Function Turing
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe
variable {b N : ℕ} [NeZero b] [NeZero N]

def Good (d : Domain) (R L : ℕ) (x : Fin 5 → ℝ) : Prop :=
  0 < x 0 ∧ x 1 < L ∧ (d = .torus → ‖![x 2,x 3]‖+1 < R)

end VelocityDetection.Effective.MachineRecipe
end

end OAI
end


