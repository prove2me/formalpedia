-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC.exists_abPart_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:02:09.476445+00:00
-- url     : https://prove2.me/submissions/b07e7492-3758-4f2b-87c9-6cac92000065

import Mathlib
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_2b.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbPartBaseChange
import Theorems.hex_75.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_AbPartBC_eBC_hom
import Theorems.hex_77.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_AbPartBC_quot_bc
import Theorems.hex_ef.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_AbPartBC_torusOver_torusExtBC
import Theorems.hex_7e.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_AbPartBC_lbIso_square
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC
open ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
variable {L L' : Type} [Field L] [Field L']
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (t : SAB H S) (L L' : Type) [Field L] [Field L'] (z : Sp L ⟶ S) (P : AbPart t z) (e : L →+* L'), ∃ (P' : AbPart t (spMap e ≫ z)) (mK : SABMap P'.tK P.tK (spMap e)) (mB : SABMap P'.tB P.tB (spMap e)), mK.φ ≫ P.m.φ = P'.m.φ ∧ mK.φ ≫ (P.τ.q ≫ P.e.hom).left = (P'.τ.q ≫ P'.e.hom).left ≫ mB.φ ∧ GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.TorusOver e P.τ P'.τ mK.φ := by
  intro E _ _ _ H S t L L' _ _ z P e
  obtain ⟨PK, cK, sK, aK, rK, mK, hK⟩ := sabPull Out.CubePf.cubePull (spMap e) P.tK
  obtain ⟨PB, cB, sB, aB, rB, mB, hB⟩ := sabPull Out.CubePf.cubePull (spMap e) P.tB
  obtain ⟨mZ, hZ⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ P.m mK
  let tK' : SAB H (Sp L') := ⟨(Over.pullback (spMap e)).obj P.tK.G, IsSemiAbelian.pullback (spMap e) P.tK.G P.tK.semi,
    OAct.pullback (spMap e) P.tK.G P.tK.act, PK, cK, sK, aK, rK⟩
  let tB' : SAB H (Sp L') := ⟨(Over.pullback (spMap e)).obj P.tB.G, IsSemiAbelian.pullback (spMap e) P.tB.G P.tB.semi,
    OAct.pullback (spMap e) P.tB.G P.tB.act, PB, cB, sB, aB, rB⟩
  let τ' : TorusExtension tK'.G := torusExtBC (spMap e) P.τ
  let e' : τ'.B ≅ tB'.G := eBC (spMap e) P.τ P.e
  have hψ : (τ'.q ≫ e'.hom).left ≫ mB.φ = mK.φ ≫ (P.τ.q ≫ P.e.hom).left := by
    rw [hK, hB]
    exact quot_bc (spMap e) P.τ P.e
  have act' : ∀ a, tK'.act.act a ≫ τ'.q ≫ e'.hom = τ'.q ≫ e'.hom ≫ tB'.act.act a := fun a => by
    change (Over.pullback (spMap e)).map (P.tK.act.act a) ≫ (Over.pullback (spMap e)).map P.τ.q ≫
      (Over.pullback (spMap e)).map P.e.hom = (Over.pullback (spMap e)).map P.τ.q ≫
      (Over.pullback (spMap e)).map P.e.hom ≫ (Over.pullback (spMap e)).map (P.tB.act.act a)
    simp only [← Functor.map_comp]
    rw [P.act a]
  have pp' : LBIso tK'.PP.L (tB'.PP.L.pull (τ'.q ≫ e'.hom).left) := by
    obtain ⟨wK, gK, -⟩ := mK.lin
    obtain ⟨wB, gB, -⟩ := mB.lin
    exact lbIso_square hψ P.tB.PP.isLB tK'.PP.isLB tB'.PP.isLB P.tK.PP.isLB ⟨wK, gK⟩ ⟨wB, gB⟩ P.pp
  have hT : TorusOver e P.τ τ' mK.φ := by
    rw [hK]
    exact torusOver_torusExtBC e P.τ
  exact ⟨⟨tK', mZ, τ', tB', e', eBC_hom (spMap e) P.τ P.e P.e_hom, act', pp'⟩, mK, mB, hZ.symm, hψ.symm, hT⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC
