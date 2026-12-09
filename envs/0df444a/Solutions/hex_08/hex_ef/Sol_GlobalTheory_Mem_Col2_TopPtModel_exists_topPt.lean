-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TopPtModel.exists_topPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:43:10.132454+00:00
-- url     : https://prove2.me/submissions/f6e7cb1b-e14e-461c-9fc1-e4e7f6e3da73

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointOverXHasAdelicPointBlockExtendMul
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_cf.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicTwistDiagonalAtPrimes
import Definitions.hex_f2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesAwayLevelAndTypePrimes
import Definitions.hex_fd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPtOfMulK1Standard
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotTopPtOne
import Theorems.hex_b1.hex_d1.Thm_GlobalTheory_Mem_Col2_TopPtModel_adAt_mul
import Theorems.hex_a4.hex_fb.Thm_GlobalTheory_Mem_Col2_TopPtModel_adAt_inv_one
import Theorems.hex_11.hex_e0.Thm_GlobalTheory_Mem_Col2_TopPtModel_prV_of_adAt
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_95.hex_61.Thm_GlobalTheory_Mem_Col2_BasePoint_exists_kStd
import Theorems.hex_65.hex_ce.Thm_GlobalTheory_Mem_Col2_TilQ_pt_tilF_gen
import Theorems.hex_b6.hex_a6.Thm_GlobalTheory_Mem_Col2_TopCh_KStd_exists_ptOf_mul_K1
import Theorems.hex_37.hex_4d.Thm_GlobalTheory_Mem_Col2_TwUnit_exists_tw
import Theorems.hex_9b.hex_aa.Thm_GlobalTheory_Mem_Col2_TwistPrimes_twist_primes_away
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TilX Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TopPtModel
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
namespace GlobalTheory.Mem.Col2.TopPtModel
theorem _root_.solution (hI : I.Ok) (hP : TC.Pins B X) (u : B.Word) (a : I.ι) : ∃ k : GA B (B.R.N B.R.m),
    (∃ p : DecoF B.fields.E (B.R.N B.R.m) ∅ ∅ ∅, PtOf k p ∧ p.deco.1.N = stdLat B.fields.E (B.R.N B.R.m)) ∧
    (∀ v : HeightOneSpectrum (𝓞 B.host.F), (B.T u : 𝓞 B.host.F) ∉ v.asIdeal → ¬ I.UnderQ a v → bc (prV (E := B.host.E) v) k = 1) ∧
    (∀ (P : (B.primes X).vT u) (r j : Fin (B.R.N B.R.m)), r.1 + 1 = B.R.N B.R.m →
      HasRes P.1 (adAt B.host.F P.1 ((k⁻¹ : GA B (B.R.N B.R.m)).1 r j))
        (if j = r then Ideal.Quotient.mk P.1.asIdeal (B.fields.conjO (X.piT u)) else 0)) ∧
    I.TopPt l Z u a k := by
  have hX := (base_fields_primes_ok B X).1
  have hPr := (base_fields_primes_ok B X).2.1
  haveI : NeZero (B.R.N B.R.m) := ⟨by have := N_m_succ B.R; omega⟩
  have hq := (TwistPrimes.twist_primes_away I hI).2 u a
  obtain ⟨k, h1, h2, h3⟩ := BasePoint.exists_kStd X hPr u (B.R.N B.R.m)
  obtain ⟨t, t1, t2, t3⟩ := TwUnit.exists_tw B.host.F B.host.E B.sp.cm (B.R.N B.R.m) ((B.primes X).vT u) (B.primes X).vGs (I.Q a)
    (fun P hP => (hq P hP).1) (X.piT u) (fun P hP => (hq P hP).2.1)
  have t4 : ∀ w, w ∉ I.Q a → conjPrime₂ w ∉ I.Q a → t.1.map (adAt B.host.F w) = 1 := fun w a1 a2 => by
    refine Matrix.ext fun i j => ?_
    exact (t3 w a1 a2 i j).trans Matrix.one_apply.symm
  have hcc : ∀ P : HeightOneSpectrum (𝓞 B.fields.E), conjPrime₂ (conjPrime₂ P) = P := fun P => by
    ext x
    rw [mem_conjP, mem_conjP, cO_cO]
  have hun : ∀ Q : HeightOneSpectrum (𝓞 B.fields.E), (conjPrime₂ Q).under (𝓞 B.fields.F) = Q.under (𝓞 B.fields.F) := fun Q => by
    ext r
    have e : cO B.fields.E (algebraMap (𝓞 B.fields.F) (𝓞 B.fields.E) r) = algebraMap (𝓞 B.fields.F) (𝓞 B.fields.E) r :=
      RingOfIntegers.ext (hX.star_F (r : B.fields.F))
    show algebraMap (𝓞 B.fields.F) (𝓞 B.fields.E) r ∈ (conjPrime₂ Q).asIdeal ↔ algebraMap (𝓞 B.fields.F) (𝓞 B.fields.E) r ∈ Q.asIdeal
    rw [mem_conjP, e]
  refine ⟨k * t, TopCh.KStd.exists_ptOf_mul_K1 _ _ _ k t t1 h1, fun v hv hu => ?_, fun P r j hr => ?_,
    TilQ.pt_tilF_gen I hI hP l Z u a k t h1 h2 h3 t1 t2⟩
  · rw [map_mul, h2 v hv, one_mul]
    exact prV_of_adAt v fun w hw => t4 w (fun h => hu ⟨w, h, hw⟩) (fun h => hu ⟨_, h, (hun w).trans hw⟩)
  · have e1 := adAt_inv_one P.1 (t4 P.1 (fun h => (hq _ h).1.1 P.2) (fun h => (hq _ h).1.2.2.1 ((hcc P.1).symm ▸ P.2)))
    have e2 := adAt_mul (F := B.host.F) (E := B.host.E) P.1 t⁻¹ k⁻¹
    rw [e1, one_mul, ← _root_.mul_inv_rev] at e2
    have e3 : adAt B.host.F P.1 (((k * t)⁻¹ : GA B (B.R.N B.R.m)).1 r j) = adAt B.host.F P.1 ((k⁻¹ : GA B (B.R.N B.R.m)).1 r j) :=
      congrFun (congrFun e2 r) j
    exact e3 ▸ h3 P r j hr
end GlobalTheory.Mem.Col2.TopPtModel
