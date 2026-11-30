-- Prove2me | solution 1 for GlobalTheory.PureTypeModel.smul_mem_range_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:25.975085+00:00
-- url     : https://prove2.me/submissions/ce7c9ab7-f55c-44b7-b2bd-26c9d339ab7c

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PureTypeModel
open PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureTypeModel
theorem _root_.solution {D : Datum H} {l : Level H} {Xo : Moduli D l} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) {Pe : (FU.Di i).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (FU.Di i) ty Pe) {k : IntermediateField ℚ ℂ} (P₀ : Out.PolAV (Sp k))
    {PC : Out.PolAV (Sp ℂ)} {ψ : PC.A.left ⟶ P₀.A.left} (hψ : IsGrpPullback PC.A P₀.A (spMap (algebraMap k ℂ)) ψ)
    (u₀ : HolUnif PC.A PC.L PC.g) (c : ℂ) (hΛ : IsQuadLattice u₀.Λ H.d c)
    {R : Type} [CommRing R] [Algebra k R] (j : R →ₐ[k] ℂ)
    (f : pullback P₀.A.hom (spMap (algebraMap k R)) ⟶ Xo.univ.t.G.left) (a : (FU.Di i).La)
    (h : ∀ (z : ℂ) (x : Sp ℂ ⟶ pullback P₀.A.hom (spMap (algebraMap k R))),
      x ≫ pullback.fst _ _ = (u₀.ex fun _ => c * z).left ≫ ψ → x ≫ pullback.snd _ _ = spMap j.toRingHom →
      x ≫ f = (FU.ex i Pe (z • Pe a)).left) (m n : ℤ) :
    ((m : ℂ) + n * ((1 + Complex.I * Real.sqrt H.d) / 2)) • Pe a ∈ Pe.range := by
  set z : ℂ := (m : ℂ) + n * ((1 + Complex.I * Real.sqrt H.d) / 2)
  have w : ((u₀.ex fun _ => c * z).left ≫ ψ) ≫ P₀.A.hom = spMap j.toRingHom ≫ spMap (algebraMap k R) := by
    rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w]
    show 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [Category.id_comp, ← Spec.map_comp]
    congr 1
    ext x; simp
  have e₁ : (u₀.ex fun _ => c * z) = 1 := (u₀.ker _).2 ((hΛ _).2 ⟨m, n, rfl⟩)
  have e₀ : (u₀.ex fun _ => c * 0) = 1 := (u₀.ker _).2 (by
    rw [mul_zero]; exact u₀.Λ.zero_mem)
  have ha := h z (pullback.lift _ _ w) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hb := h 0 (pullback.lift _ _ w) (by rw [pullback.lift_fst, e₁, e₀]) (pullback.lift_snd _ _ _)
  rw [hb, zero_smul, (FU.ex_ker i Pe hP 0).2 (zero_mem _)] at ha
  exact (FU.ex_ker i Pe hP _).1 (Over.OverMorphism.ext ha).symm
end GlobalTheory.PureTypeModel
