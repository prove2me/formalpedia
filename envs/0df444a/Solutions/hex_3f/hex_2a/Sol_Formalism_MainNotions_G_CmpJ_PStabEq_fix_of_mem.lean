-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PStabEq.fix_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:22:31.553759+00:00
-- url     : https://prove2.me/submissions/2565d678-9620-4270-a9e3-ff6238eca826

import Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Theorems.hex_c7.hex_09.Thm_Formalism_MainNotions_G_CmpJ_PStabEq_int_of_eQ
import Theorems.hex_9b.hex_2c.Thm_Formalism_MainNotions_G_CmpJ_PStabEq_ff_quot
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_54.hex_4b.Thm_Formalism_L2_G_Cmp_LocAt_isPt_smul
import Theorems.hex_b2.hex_45.Thm_Formalism_L2_G_Cmp_colSpan_eq
import Theorems.hex_5a.hex_82.Thm_Formalism_L2_G_Cmp_gMap_std_eq_iff
import Theorems.hex_36.hex_02.Thm_Formalism_L2_G_Cmp_stabStd_iff
import Theorems.hex_9e.hex_4c.Thm_Formalism_L2_G_awayEx_of
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PStabEq
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
variable {A : LocAt F E n G} (S : StepLevel F E σ J T f bad)
variable {S}
variable (H : LocGood σ J A) (hW : LocInt A) (hH : LocHyp S A) (hHc : LocHypC S A) (hbad : ∀ w ∈ bad, ((p : ℕ) : 𝓞 F) ∉ w.asIdeal)
  (hA : A.ActB)
  (hΓ : ∀ i (γ : (G.lev i).Γ), (A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i ∈
        UPts σ J (FiniteAdeleRing (𝓞 F) F) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w)
        ((A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i) ∈ S.Uloc w)
  (hU : ∀ i (γ : (G.lev i).Γ), A.gamI i γ ∈ UJ (σ : E →+* E) J)
include H hW hHc hA hΓ
namespace Formalism.MainNotions.G.CmpJ.PStabEq
theorem _root_.solution (i : G.comp) (L : G.P.Tup) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hx : A.IsPt i g x.1) (γ : (G.lev i).Γ)
    (hm : x.1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1 ∈ S.U) : (G.lev i).smul γ L = L := by
  obtain ⟨κ, hκ⟩ := awayEx_of H S hΓ i γ
  have hx' := A.isPt_smul hA i g x.1 κ.1 hx γ hκ
  have hmU : x.1⁻¹ * (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1 * κ.1⁻¹) ∈ S.U := by
    have : x.1⁻¹ * (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1 * κ.1⁻¹) =
        (x.1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * x.1) * κ.1⁻¹ := by group
    rw [this]
    exact S.U.mul_mem hm (S.U.inv_mem κ.2)
  funext v
  have hloc := ((S.U_eq _).1 hmU).2 (A.pl v).1
  obtain ⟨h1, h2⟩ := hHc v _ hloc
  rw [ff_quot i g _ x.1 _ hx hx' v] at h1 h2
  rw [← map_inv, ← map_inv] at h2
  have hst : (g v)⁻¹ * ((G.lev i).act v γ * g v) ∈ stabStd (k := G.P.m + 1) (Qq := G.P.Qq v) (G.P.W v) :=
    (stabStd_iff _ _).2 ⟨int_of_eQ hW v _ h1, int_of_eQ hW v _ h2⟩
  rw [smul_colSpan i γ L g hL v, hL v, colSpan_eq, colSpan_eq]
  exact (gMap_std_eq_iff _ _ _).2 hst
end Formalism.MainNotions.G.CmpJ.PStabEq
