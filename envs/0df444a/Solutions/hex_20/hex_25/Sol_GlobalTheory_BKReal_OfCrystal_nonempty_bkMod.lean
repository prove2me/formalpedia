-- Prove2me | solution 1 for GlobalTheory.BKReal.OfCrystal.nonempty_bkMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:28:31.893518+00:00
-- url     : https://prove2.me/submissions/1ffcf68f-6dc3-4931-8afc-eb7332acc11b

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Theorems.hex_01.hex_7c.Thm_GlobalTheory_BKReal_OfCrystal_exists_ident_of_basis
import Theorems.hex_fa.hex_b7.Thm_FactorialMulEvaluation_Bridge_CrisIncl_FactorialMulEvaluationLemmas_general
import Theorems.hex_fe.hex_98.Thm_GlobalTheory_BKReal_PiSys_isUnit_inclW_ev_eis
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_90.hex_9a.Thm_GlobalTheory_Prism_LocalValue_general


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O : Type} (K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
variable {K}
namespace GlobalTheory.BKReal.OfCrystal
theorem _root_.solution (BS : GlobalTheory.Published.BhattScholzeCrystallineLattices) (T : Lat a O K ϖ)
    (h : letI := zlLat T; ∃ E : FCrys l ↥(OL (ϖ.field a)), IsRealisation (ϖ.field a) E ↥T.L.T (actZ T)) :
    Nonempty (BKMod t ϖ T) := by
  letI := zlLat T
  obtain ⟨E, j, H⟩ := h
  have : IsLocalRing (ϖ.prism a).A := inferInstanceAs (IsLocalRing (Wq l a)⟦X⟧)
  obtain ⟨q, β, c₀, hc₀, hφ, hφ'⟩ := LocalValue.general (ϖ.toAinf a) E H.bc
    (fun y => TensorProduct.map (frobW l).toLinearMap LinearMap.id y) H.j_φ
    (Q := eis l a e) (Ideal.mem_span_singleton_self _) ((inclW l).comp (ϖ.ev a)) (fun _ => rfl)
    (ϖ.isUnit_inclW_ev_eis a).ne_zero
  letI : Module (Wq l a)⟦X⟧ (E.M (ϖ.prism a)) := E.mod (ϖ.prism a)
  obtain ⟨n, P, I, hI⟩ := exists_ident_of_basis t ϖ T (M := E.M (ϖ.prism a)) β
    (j.toAddMonoidHom.comp (E.tr (ϖ.toAinf a)).toAddMonoidHom) c₀
    (fun s x => (congrArg j ((E.tr (ϖ.toAinf a)).map_smulₛₗ s x)).trans (j.map_smulₛₗ _ _)) hc₀ hφ hφ'
    fun o y => by
      obtain ⟨u, hu, -⟩ := (BS l _ _ _ H.ainf).2 _ _ _ _ E E j j H H (mulZ T o)
        fun g x => ((T.actT g).map_smul o x).symm
      exact ⟨u.u _ y, (congrArg j (u.u_tr (ϖ.toAinf a) y).symm).trans (hu _)⟩
  exact ⟨⟨n, P, I, E, j, H, hI⟩⟩
end GlobalTheory.BKReal.OfCrystal
