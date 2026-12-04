-- Prove2me | solution 1 for GlobalTheory.Mem.LevZero.mem_Uloc_iff_iwU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:40:18.318771+00:00
-- url     : https://prove2.me/submissions/a055df3d-3d79-451b-86d1-d5421604a066

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_1d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLevelOfStepZeroFormsLevelTrueColumns
import Theorems.hex_e5.hex_d0.Thm_GlobalTheory_Mem_LevZero_inJ_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_55.hex_b9.Thm_Formalism_L2_G_Triv_closure_upperUni
import Theorems.hex_50.hex_a7.Thm_Formalism_L2_G_self_dual_lattice_at
import Theorems.hex_74.hex_91.Thm_Formalism_L2_G_split_integral_completion
import Theorems.hex_1d.hex_5b.Thm_Formalism_L2_G_toFr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e2.hex_e4.Thm_UpperTheory_Reformulated_B_Qe27_closure_upperUni


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevZero
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.LevZero
theorem _root_.solution (S : Formalism.L2.Forms.StepLevel F E σ J T f bad) {G : GLoc F E σ gp} {a t nb skip fc : ℕ}
    (L : GLev S G a t nb skip fc false) (ha : n ≤ a) (hfc : n ≤ fc) (i : Fin 2) (v : HeightOneSpectrum (𝓞 F))
    (hv : (gp i : 𝓞 F) ∈ v.asIdeal) (hT : (T : 𝓞 F) ∉ v.asIdeal) (x : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hx : x ∈ UPts σ J (v.adicCompletion F)) :
    x ∈ S.Uloc v ↔ (L.fr i v hv)⁻¹ * bc ((RingHom.fst _ _).comp (G.sp i v hv).toRingHom) x * L.fr i v hv ∈ iwU F n v := by
  have hst : Formalism.L2.G.SplitStabL σ J v (G.sp i v hv) S.Lb (L.fr i v hv) :=
    Formalism.L2.G.splitStabL_of σ J v (G.sp i v hv) S.Lb (L.fr i v hv) (G.sp_sig i v hv)
      (Formalism.L2.G.split_integral_completion F E v _ (G.sp_alg i v hv))
      (Formalism.L2.G.self_dual_lattice_at F E n σ J v S.Lb T S.Lb_fin (fun x hx y hy => S.Lb_int y hy x hx)
        (fun y hy => S.Lb_dual y hy) hT) (L.fr_lat i v hv)
  have h1 := hst x hx
  rw [Formalism.L2.G.toFr_apply] at h1
  have key : ∀ g : GL (Fin n) (v.adicCompletionIntegers F),
      bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) g =
        (L.fr i v hv)⁻¹ * bc ((RingHom.fst _ _).comp (G.sp i v hv).toRingHom) x * L.fr i v hv →
      (InJ a t fc false (redM F v (G.mat i v hv (L.fr i v hv) x)) ↔
        redGL (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) g ∈ upperUni n _) := by
    intro g hg
    have e : G.mat i v hv (L.fr i v hv) x =
        (bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) g : GL (Fin n) (v.adicCompletion F)).1 := by
      rw [hg]; rfl
    rw [e, Formalism.L2.G.redM_bc]
    exact inJ_iff (k := Formalism.L2.Forms.kv F v) ha hfc _
  constructor
  · intro hU
    have hlev := S.Uloc_lev v hU
    obtain ⟨g, hg⟩ := h1.1 hlev
    exact Subgroup.mem_map.2 ⟨g, Subgroup.subset_closure ((key g hg).1 ((L.mem i v hv x hlev).1 hU)), hg⟩
  · intro hI
    obtain ⟨g, hg, e⟩ := Subgroup.mem_map.1 hI
    exact (L.mem i v hv x (h1.2 ⟨g, e⟩)).2
      ((key g e).2 (Formalism.L2.G.Triv.closure_upperUni _ _ (Subgroup.mem_comap.1 hg)))
end GlobalTheory.Mem.LevZero
