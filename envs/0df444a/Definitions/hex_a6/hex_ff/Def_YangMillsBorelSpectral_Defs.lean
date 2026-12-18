-- Prove2me | Definitions.hex_a6.hex_ff.Def_YangMillsBorelSpectral_Defs
-- name    : YangMillsBorelSpectral_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T07:41:55.81399+00:00
-- url     : https://prove2.me/theorems/a6ff57f8-a18c-5927-b1dc-fe916c36b8b7
-- title:
--   Borel spectral data and canonical positive-sector construction
-- statement:
--   A measurable/Borel spectral interface keeps support, finite-measure and correlation facts, but places the projection, idempotence, adjointness and disjoint-family laws only on measurable sets. It is a separately named interface, not a weakening of the retained all-set `Data` theorem.
--
--   `ofPVMSpectral` constructs such data from an arbitrary real PVM under the explicit condition $\nu_x((-\infty,0))=0$ for every vector $x$. It uses the already proved cutoff Laplace spectral operator and correlation identity. Projection and scalar measure are recovered by `rfl`. An additional `StrongData` extension retains unconditional `HasSum` on measurable disjoint families.
-- source:
--   New Borel-compatible interface for the real projection-valued measure framework in Ezzeri Esa, `lean-spectral-theory`, revision d19e279f0ab244657f02ce678e8d67fa69e2f407: https://github.com/savarin/lean-spectral-theory/tree/d19e279f0ab244657f02ce678e8d67fa69e2f407/Spectral/PVM . The retained all-set `PVM.Data` source is unchanged; this is a separately named interface taking into account the actual measurable-only upstream law hypotheses.

import Definitions.hex_64.hex_07.Def_Spectral_PVM_Unbounded
import Definitions.hex_26.hex_ac.Def_SpectralLaplaceCore_Defs
import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
import Definitions.hex_71.hex_44.Def_YangMillsPvmLaplaceGenerator_Defs
import Theorems.hex_93.hex_2c.Thm_PVM_proj_union
import Theorems.hex_f2.hex_7a.Thm_YangMills_SpectralAudit_PvmBridge_inner_integral_nonnegativeLaplaceKernel_self

namespace YangMills.SpectralAudit.PvmBridge

open MeasureTheory Set Filter Function Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For a genuine projection-valued measure, annihilation of a vector at a measurable set
is equivalent to nullity of the scalar spectral measure at that set. -/
theorem proj_apply_eq_zero_iff_scalarMeasure_eq_zero [CompleteSpace E]
    (E_pvm : PVM E) (x : E) (S : Set ℝ) (hS : MeasurableSet S) :
    E_pvm.proj S x = 0 ↔ E_pvm.scalarMeasure x S = 0 := by
  rw [E_pvm.scalarMeasure_apply x S hS, E_pvm.scalarContent_eq_norm_sq x S hS]
  constructor
  · intro hx
    simp [hx]
  · intro hmass
    have hzero : ‖E_pvm.proj S x‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hmass
    have hsq : ‖E_pvm.proj S x‖ ^ 2 = 0 := le_antisymm hzero (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)


end YangMills.SpectralAudit.PvmBridge

/-! Temporary interface-proposal code.  The accepted `PVM.Data` is unchanged. -/
namespace YangMills.SpectralAudit.PVM.MeasurableProposal

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable section

/-- Honest measurable-set weakening: no law mentions nonmeasurable values of `E`. -/
structure MeasurableData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  E : Set ℝ → H →L[ℂ] H
  S : ℝ → H →L[ℂ] H
  μ : H → Measure ℝ
  E_empty : E ∅ = 0
  E_univ : E Set.univ = 1
  E_inter : ∀ s t, MeasurableSet s → MeasurableSet t →
    E (s ∩ t) = (E s).comp (E t)
  E_union_disjoint : ∀ {s t}, MeasurableSet s → MeasurableSet t →
    Disjoint s t → E (s ∪ t) = E s + E t
  E_iUnion_tendsto : ∀ (u : ℕ → Set ℝ),
    (∀ n, MeasurableSet (u n)) →
    (∀ m n, m ≠ n → Disjoint (u m) (u n)) →
      ∀ x, Tendsto (fun n => ∑ i ∈ Finset.range n, E (u i) x)
        atTop (nhds (E (⋃ n, u n) x))
  E_adjoint : ∀ s, MeasurableSet s → ∀ x y,
    inner ℂ (E s x) y = inner ℂ x (E s y)
  E_idem_apply : ∀ s, MeasurableSet s → ∀ x, E s (E s x) = E s x
  μ_finite : ∀ x, IsFiniteMeasure (μ x)
  μ_support : ∀ x, μ x (Iio 0) = 0
  annihilates_iff : ∀ s, MeasurableSet s → ∀ x, E s x = 0 ↔ μ x s = 0
  correlation : ∀ x t, 0 ≤ t →
    inner ℂ x (S t x) = (diagonalLaplace (μ x) t : ℂ)

/-- The retained all-set interface proves the proposed measurable interface. -/
def ofData (D : YangMills.SpectralAudit.PVM.Data H) : MeasurableData H where
  E := D.E
  S := D.S
  μ := D.μ
  E_empty := D.E_empty
  E_univ := D.E_univ
  E_inter := fun s t _ _ => D.E_inter s t
  E_union_disjoint := fun _ _ hdisj => D.E_union_disjoint hdisj
  E_iUnion_tendsto := fun u _ hpair x =>
    (D.E_iUnion_strong u hpair x).tendsto_sum_nat
  E_adjoint := fun s _ => D.E_adjoint s
  E_idem_apply := fun s _ => D.E_idem_apply s
  μ_finite := D.μ_finite
  μ_support := D.μ_support
  annihilates_iff := fun s _ => D.annihilates_iff s
  correlation := D.correlation

/-- Support and semigroup/correlation data are additional inputs, not consequences of `PVM`. -/
noncomputable def ofPVM [CompleteSpace H] (p : PVM H)
    (S : ℝ → H →L[ℂ] H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0)
    (hcorrelation : ∀ x t, 0 ≤ t →
      inner ℂ x (S t x) = (diagonalLaplace (p.scalarMeasure x) t : ℂ)) :
    MeasurableData H where
  E := p.proj
  S := S
  μ := p.scalarMeasure
  E_empty := p.empty
  E_univ := p.univ
  E_inter := fun s t hs ht => p.inter s t hs ht
  E_union_disjoint := fun hs ht hdisj => p.proj_union hs ht hdisj
  E_iUnion_tendsto := by
    intro u hmeas hpair x
    exact p.countably_additive u hmeas hpair x
  E_adjoint := by
    intro s hs x y
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,
      (p.isOrthogonalProjection s hs).1]
  E_idem_apply := by
    intro s hs x
    have h := congrArg (fun T : H →L[ℂ] H => T x)
      (p.isOrthogonalProjection s hs).2
    exact h
  μ_finite := fun x => p.scalarMeasure_isFiniteMeasure x
  μ_support := hsupport
  annihilates_iff := by
    intro s hs x
    exact YangMills.SpectralAudit.PvmBridge.proj_apply_eq_zero_iff_scalarMeasure_eq_zero
      p x s hs
  correlation := hcorrelation

/-- The adapter literally retains the implementing total projection function;
only its laws, not its definitional values, are restricted to measurable sets. -/
lemma ofPVM_proj [CompleteSpace H] (p : PVM H)
    (S : ℝ → H →L[ℂ] H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0)
    (hcorrelation : ∀ x t, 0 ≤ t →
      inner ℂ x (S t x) = (diagonalLaplace (p.scalarMeasure x) t : ℂ)) :
    (ofPVM p S hsupport hcorrelation).E = p.proj := rfl

lemma ofPVM_scalarMeasure [CompleteSpace H] (p : PVM H)
    (S : ℝ → H →L[ℂ] H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0)
    (hcorrelation : ∀ x t, 0 ≤ t →
      inner ℂ x (S t x) = (diagonalLaplace (p.scalarMeasure x) t : ℂ)) :
    (ofPVM p S hsupport hcorrelation).μ = p.scalarMeasure := rfl

/-- Retaining `HasSum` on measurable families is a further strengthening of the
upstream sequential convergence law.  The next adapter takes this promotion as
an explicit input rather than asserting it without proof. -/
structure StrongData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    extends MeasurableData H where
  E_iUnion_strong : ∀ (u : ℕ → Set ℝ),
    (∀ n, MeasurableSet (u n)) →
    (∀ m n, m ≠ n → Disjoint (u m) (u n)) →
      ∀ x, HasSum (fun n => E (u n) x) (E (⋃ n, u n) x)

/-- The old interface determines the strong measurable variant. -/
def strongOfData (D : YangMills.SpectralAudit.PVM.Data H) : StrongData H where
  toMeasurableData := ofData D
  E_iUnion_strong := fun u _ hpair => D.E_iUnion_strong u hpair

/-- Conditional strong adapter: unlike `ofPVM`, this retains the exact `HasSum`
shape, with its proof supplied separately. -/
noncomputable def strongOfPVM [CompleteSpace H] (p : PVM H)
    (S : ℝ → H →L[ℂ] H)
    (hstrong : ∀ (u : ℕ → Set ℝ), (∀ n, MeasurableSet (u n)) →
      (∀ m n, m ≠ n → Disjoint (u m) (u n)) →
      ∀ x, HasSum (fun n => p.proj (u n) x) (p.proj (⋃ n, u n) x))
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0)
    (hcorrelation : ∀ x t, 0 ≤ t →
      inner ℂ x (S t x) = (diagonalLaplace (p.scalarMeasure x) t : ℂ)) :
    StrongData H where
  toMeasurableData := ofPVM p S hsupport hcorrelation
  E_iUnion_strong := hstrong

open YangMills.SpectralAudit.PvmBridge

/-- A total semigroup field made from the checked cutoff spectral integral;
its values at negative physical times are irrelevant to `correlation`. -/
noncomputable def canonicalSemigroup [CompleteSpace H] (p : PVM H) (t : ℝ) : H →L[ℂ] H :=
  if ht : 0 ≤ t then spectralLaplace p t ht else 0

lemma canonicalSemigroup_eq [CompleteSpace H] (p : PVM H) {t : ℝ} (ht : 0 ≤ t) :
    canonicalSemigroup p t = spectralLaplace p t ht := by
  exact dif_pos ht

/-- Fully canonical semigroup/correlation construction, assuming only the stated
nonnegative-support condition in addition to the real PVM. -/
noncomputable def ofPVMSpectral [CompleteSpace H] (p : PVM H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0) : MeasurableData H :=
  ofPVM p (canonicalSemigroup p) hsupport (by
    intro x t ht
    rw [canonicalSemigroup_eq p ht, spectralLaplace]
    exact inner_integral_nonnegativeLaplaceKernel_self p x ht (hsupport x))

lemma ofPVMSpectral_proj [CompleteSpace H] (p : PVM H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0) :
    (ofPVMSpectral p hsupport).E = p.proj := rfl

lemma ofPVMSpectral_scalarMeasure [CompleteSpace H] (p : PVM H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0) :
    (ofPVMSpectral p hsupport).μ = p.scalarMeasure := rfl

/-- Projection onto the strictly positive-energy Borel sector. -/
def nonvacuum (D : MeasurableData H) : H →L[ℂ] H := D.E (Ioi 0)

/-- The gap predicate uses only the Borel interval `Ioo 0 m`. -/
def GapAt (D : MeasurableData H) (m : ℝ) : Prop := D.E (Ioo 0 m) = 0

lemma nonvacuum_zero_measure (D : MeasurableData H) (x : H) :
    D.μ (nonvacuum D x) {0} = 0 := by
  apply (D.annihilates_iff {0} (measurableSet_singleton 0) (nonvacuum D x)).mp
  have hset : {0} ∩ Ioi 0 = (∅ : Set ℝ) := by ext y; simp
  have hc : (D.E {0}).comp (D.E (Ioi 0)) = 0 := by
    rw [← D.E_inter _ _ (measurableSet_singleton 0) measurableSet_Ioi,
      hset, D.E_empty]
  change D.E {0} (D.E (Ioi 0) x) = 0
  exact congrArg (fun F : H →L[ℂ] H => F x) hc

/-- The arbitrary-set helper needs a new measurability premise. -/
lemma nonvacuum_low_comp (D : MeasurableData H) {s : Set ℝ}
    (hsmeas : MeasurableSet s) (hs : s ⊆ Ioi 0) (z : H) :
    nonvacuum D (D.E s z) = D.E s z := by
  have hcomp : (D.E (Ioi 0)).comp (D.E s) = D.E s := by
    rw [← D.E_inter _ _ measurableSet_Ioi hsmeas]
    congr 1
    exact inter_eq_self_of_subset_right hs
  exact congrArg (fun F : H →L[ℂ] H => F z) hcomp

lemma low_mem_range_nonvacuum (D : MeasurableData H) {s : Set ℝ}
    (hsmeas : MeasurableSet s) (hs : s ⊆ Ioi 0) (z : H) :
    D.E s z ∈ LinearMap.range (nonvacuum D).toLinearMap :=
  ⟨D.E s z, nonvacuum_low_comp D hsmeas hs z⟩

/-- The existing density definition is independent of measurability. -/
def DenseTestFamily (D : MeasurableData H) (𝒟 : Set H) : Prop :=
  (↑(LinearMap.range (nonvacuum D).toLinearMap) : Set H) ⊆
    closure ((nonvacuum D) '' 𝒟)

/-- The dense-low-nullity proof survives; only the general helper and the final
idempotence rewrite need Borel certificates. -/
lemma gap_of_low_projection_null (D : MeasurableData H) {m : ℝ}
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟)
    (hzero : ∀ d ∈ 𝒟, D.μ (nonvacuum D d) (Ioo 0 m) = 0) :
    GapAt D m := by
  have hsubset : (nonvacuum D) '' 𝒟 ⊆ (D.E (Ioo 0 m)).ker := by
    rintro y ⟨d, hd, rfl⟩
    exact (D.annihilates_iff (Ioo 0 m) measurableSet_Ioo (nonvacuum D d)).mpr
      (hzero d hd)
  have hclosed : IsClosed ((D.E (Ioo 0 m)).ker : Set H) :=
    ContinuousLinearMap.isClosed_ker _
  have hclosure : closure ((nonvacuum D) '' 𝒟) ⊆ (D.E (Ioo 0 m)).ker :=
    closure_minimal hsubset hclosed
  have hlowrange := low_mem_range_nonvacuum D (s := Ioo 0 m)
    measurableSet_Ioo (fun x hx => hx.1)
  ext z
  have hz : D.E (Ioo 0 m) (D.E (Ioo 0 m) z) = 0 :=
    hclosure (hdense (hlowrange z))
  rw [D.E_idem_apply _ measurableSet_Ioo] at hz
  exact hz

lemma low_projection_of_measure_zero (D : MeasurableData H) {m : ℝ}
    (z : H) (hz : D.μ (nonvacuum D z) (Ioo 0 m) = 0) :
    D.E (Ioo 0 m) (nonvacuum D z) = 0 := by
  exact (D.annihilates_iff (Ioo 0 m) measurableSet_Ioo (nonvacuum D z)).mpr hz

lemma gap_nonneg (D : MeasurableData H) (m : ℝ) :
    GapAt D m → ∀ x, D.μ x (Ioo 0 m) = 0 := by
  intro hgap x
  apply (D.annihilates_iff (Ioo 0 m) measurableSet_Ioo x).mp
  rw [GapAt] at hgap
  rw [hgap, zero_apply]

/-- Correlation is used at physical times only, exactly as before. -/
def cor (D : MeasurableData H) (x : H) (t : ℝ) : ℝ :=
  (inner ℂ x (D.S t x)).re

lemma cor_eq_laplace (D : MeasurableData H) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    cor D x t = diagonalLaplace (D.μ x) t := by
  rw [cor, D.correlation x t ht, Complex.ofReal_re]

lemma cor_nonneg (D : MeasurableData H) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cor D x t := by
  rw [cor_eq_laplace D x ht]
  exact diagonalLaplace_nonneg _ _

end
end YangMills.SpectralAudit.PVM.MeasurableProposal

#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.ofData
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.ofPVM
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.strongOfData
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.strongOfPVM
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.ofPVMSpectral
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.nonvacuum_zero_measure
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.nonvacuum_low_comp
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.low_projection_of_measure_zero
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.gap_nonneg
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.gap_of_low_projection_null
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.cor_nonneg
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.ofPVMSpectral_proj
#print axioms YangMills.SpectralAudit.PVM.MeasurableProposal.ofPVMSpectral_scalarMeasure


