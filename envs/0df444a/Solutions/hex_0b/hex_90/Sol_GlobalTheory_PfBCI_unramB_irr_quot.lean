-- Prove2me | solution 1 for GlobalTheory.PfBCI.unramB_irr_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:00:11.516754+00:00
-- url     : https://prove2.me/submissions/40b2dc71-7182-43b7-aceb-8bd843ca186f

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumHeckeEigenvalueGeneratingSeriesGL
import Definitions.hex_51.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_UnramB
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_c5.hex_05.Thm_GlobalTheory_FinZeta_GLSeries_exists_irrSmooth_quot
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_LFun_IsSatVecGL_of_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_LFun_IsSatVecU_of_map
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_LFun_SatCompare_isOpen_isCompact_KGL
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_f0.hex_f0.Thm_GlobalTheory_LocGL_map_fixed_of_surjective
import Theorems.hex_e1.hex_a0.Thm_GlobalTheory_OpTrace_mem_fixed
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PfBCI
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.PfBCI
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (hρs : IsSmooth ρ) {f0 : V} (hf0ne : f0 ≠ 0)
    (hf0K : f0 ∈ fixed ρ (GlobalTheory.LFun.KGL w n)) (B : Multiset ℂˣ)
    (hsat : ∀ f ∈ fixed ρ (GlobalTheory.LFun.KGL w n), f ≠ 0 → GlobalTheory.LFun.IsSatVecGL w ρ f B) :
    ∃ P : SmIrr (GL (Fin n) (w.adicCompletion E)), GlobalTheory.SmGL.IsSubquotient P.ρ ρ ∧
      GlobalTheory.LGrp.IsSpherical P.ρ (GlobalTheory.LFun.KGL w n) ∧ GlobalTheory.LFun.HasSatGL w P.ρ B := by
  obtain ⟨hKo, hKc⟩ := GlobalTheory.LFun.SatCompare.isOpen_isCompact_KGL w n

  obtain ⟨W, _, _, π, q, hπ, hq, hq0⟩ :=
    GlobalTheory.FinZeta.GLSeries.exists_irrSmooth_quot (ρ) hKo hf0ne hf0K
  have hπs := hπ.1
  have hπi := hπ.2
  let S : Subrepresentation (ρ) :=
    ⟨GlobalTheory.FinZeta.GLSeries.cyc (ρ) f0, by
      intro g u hu
      exact GlobalTheory.FinZeta.GLSeries.cyc_stable _ f0 g u hu⟩
  have hqi : ∀ g (y : S.toSubmodule), q (S.toRepresentation g y) = π g (q y) := fun g y => hq g y
  let qI : S.toRepresentation.IntertwiningMap π :=
    { toLinearMap := q, isIntertwining' := fun g => LinearMap.ext fun y => hqi g y }
  have hqs : Function.Surjective q := by
    let T : Subrepresentation π := ⟨LinearMap.range q, by
      intro g u hu
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hu
      exact LinearMap.mem_range.2 ⟨_, hq g y⟩⟩
    haveI : IsSimpleOrder (Subrepresentation π) := hπi
    rcases eq_bot_or_eq_top T with hT | hT
    · exfalso
      have hm : q ⟨f0, GlobalTheory.FinZeta.GLSeries.self_mem_cyc _ f0⟩ ∈ T.toSubmodule := LinearMap.mem_range_self q _
      rw [hT] at hm
      exact hq0 ((Submodule.mem_bot ℂ).1 hm)
    · intro z
      have hz : z ∈ T.toSubmodule := by
        rw [hT]
        exact Submodule.mem_top
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hz
      exact ⟨y, hy⟩
  have hSs : IsSmooth S.toRepresentation := fun y => by
    refine (congrArg IsOpen ?_).mpr (hρs y.1)
    ext g
    exact Subtype.ext_iff
  let P : SmIrr (GL (Fin n) (w.adicCompletion E)) := ⟨W, π, hπs, hπi⟩
  have hy0K : q ⟨f0, GlobalTheory.FinZeta.GLSeries.self_mem_cyc _ f0⟩ ∈ fixed π (GlobalTheory.LFun.KGL w n) :=
    GlobalTheory.LGrp.mem_fixed.2 fun k hk => by
      rw [← hq]
      congr 1
      exact Subtype.ext (GlobalTheory.LGrp.mem_fixed.1 hf0K k hk)
  have hsph : GlobalTheory.LGrp.IsSpherical P.ρ (GlobalTheory.LFun.KGL w n) := (Submodule.ne_bot_iff _).2 ⟨_, hy0K, hq0⟩
  refine ⟨P, ⟨S, qI, fun z => hqs z⟩, hsph, hsph, fun x hx hx0 => ?_⟩
  have hx' : x ∈ (fixed S.toRepresentation (GlobalTheory.LFun.KGL w n)).map qI.toLinearMap := by
    rw [GlobalTheory.LocGL.map_fixed_of_surjective hSs hKc (f := qI) fun z => hqs z]
    exact hx
  obtain ⟨u, hu, hux⟩ := Submodule.mem_map.1 hx'
  have hqu : q u = x := hux
  have hu0 : u ≠ 0 := fun e => hx0 (by rw [← hqu, e, map_zero])
  have huK : u.1 ∈ fixed (ρ) (GlobalTheory.LFun.KGL w n) :=
    GlobalTheory.LGrp.mem_fixed.2 fun k hk => congrArg Subtype.val (GlobalTheory.LGrp.mem_fixed.1 hu k hk)
  have hu1 : GlobalTheory.LFun.IsSatVecGL w (ρ) u.1 B :=
    hsat _ huK fun e => hu0 (Subtype.ext e)
  have hu2 : GlobalTheory.LFun.IsSatVecGL w S.toRepresentation u B :=
    GlobalTheory.LFun.IsSatVecGL.of_map (ρ' := ρ) S.toSubmodule.subtype (fun _ _ => rfl) Subtype.val_injective hu1
  have hu3 : GlobalTheory.LFun.IsSatVecGL w π (q u) B :=
    hu2.map (ρ' := π) q (fun g y => hqi g y) (by rw [hqu]; exact hx0)
  rw [hqu] at hu3
  exact hu3
end GlobalTheory.PfBCI
