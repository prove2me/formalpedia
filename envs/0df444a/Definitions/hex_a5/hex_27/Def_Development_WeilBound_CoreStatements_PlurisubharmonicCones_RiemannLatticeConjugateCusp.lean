-- Prove2me | Definitions.hex_a5.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeConjugateCusp
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeConjugateCusp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:57:26.730183+00:00
-- url     : https://prove2.me/theorems/a5270eb5-7770-5abf-aae1-ea66c26c8153
-- title:
--   Riemann Lattice Conjugate Cusp
-- statement:
--   Definitions and structural lemmas for Riemann Lattice Conjugate Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RiemannLatticeConjugateCusp.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
namespace LevelTowerAlt
section
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ]
def conjL (f : Module.End ℂ (Fin g → ℂ)) : Module.End ℂ (Fin g → ℂ) where
  toFun x := star (f (star x))
  map_add' x y := by rw [star_add, map_add, star_add]
  map_smul' c x := by rw [star_smul, map_smul, star_smul, star_star, RingHom.id_apply]
theorem conjL_apply (f : Module.End ℂ (Fin g → ℂ)) (x : Fin g → ℂ) : conjL f x = star (f (star x)) := rfl
def conjB (ρ : 𝓞 E →+* Module.End ℂ (Fin g → ℂ)) : 𝓞 E →+* Module.End ℂ (Fin g → ℂ) where
  toFun a := conjL (ρ a)
  map_one' := LinearMap.ext fun x => by simp [conjL_apply]
  map_mul' a b := LinearMap.ext fun x => by simp [conjL_apply]
  map_zero' := LinearMap.ext fun x => by simp [conjL_apply]
  map_add' a b := LinearMap.ext fun x => by simp [conjL_apply]
omit [NumberField E] [IsCMField E] in
theorem conjB_star (ρ : 𝓞 E →+* Module.End ℂ (Fin g → ℂ)) (a : 𝓞 E) (x : Fin g → ℂ) :
    conjB ρ a (star x) = star (ρ a x) := by
  show star (ρ a (star (star x))) = _
  rw [star_star]
theorem dot_conj (H : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ) :
    z ⬝ᵥ H.map (starRingEnd ℂ) *ᵥ star w = conj (star z ⬝ᵥ H *ᵥ star (star w)) := by
  simp only [dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply, Pi.star_apply, Complex.star_def,
    Complex.conj_conj]
def conjLat (R : RiemLat E g Λ) : RiemLat E g Λ where
  free := R.free
  fin := R.fin
  rank := R.rank
  form := -R.form
  alt x := neg_eq_zero.2 (R.alt x)
  unimod := neg_involutive.bijective.comp R.unimod
  adj a a' h x y := congrArg Neg.neg (R.adj a a' h x y)
  P := (starAddEquiv : (Fin g → ℂ) ≃+ (Fin g → ℂ)).toAddMonoidHom.comp R.P
  Hm := R.Hm.map (starRingEnd ℂ)
  herm := R.herm.map _ fun _ => rfl
  pos z hz := by
    rw [dot_conj, Complex.conj_re]
    exact R.pos (star z) (star_ne_zero.2 hz)
  im x y := by
    show (star (R.P x) ⬝ᵥ R.Hm.map (starRingEnd ℂ) *ᵥ star (star (R.P y))).im = ((-(R.form x y) : ℤ) : ℝ)
    rw [dot_conj]
    simp only [star_star (R.P x), star_star (R.P y)]
    rw [Complex.conj_im, R.im, Int.cast_neg]
  B := conjB R.B
  act a x := by
    show star (R.P (a • x)) = conjB R.B a (star (R.P x))
    rw [conjB_star, R.act]
end
end LevelTowerAlt


