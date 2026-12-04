-- Prove2me | solution 1 for GlobalTheory.ZH.AbelianLocus.abelian_locus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:22:26.764357+00:00
-- url     : https://prove2.me/submissions/a11d79c3-cc2c-4328-8d8b-33a22d04e36c

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_9c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTestOfGeometricTestStatement
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_d0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CharEqZeroOfIsProper
import Theorems.hex_22.hex_7f.Thm_GlobalTheory_ZH_AbelianLocus_char_eq_zero_of_isProper
import Theorems.hex_f7.hex_fb.Thm_GlobalTheory_ZH_AbelianLocus_perp_top_eq_bot
import Theorems.hex_3a.hex_b8.Thm_GlobalTheory_ZH_AbelianLocus_mem_G
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_T_exists_geometricTest_map_classicalPoint
import Theorems.hex_69.hex_6b.Thm_GlobalTheory_T_exists_uniformisationTest_of_geometricTest
import Theorems.hex_46.hex_f3.Thm_GlobalTheory_ZH_OpenPart_TT_le_TT
import Theorems.hex_90.hex_99.Thm_GlobalTheory_ZH_OpenPart_isOpen_supI_subset
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.AbelianLocus
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.AbelianLocus
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), BaseFacts S M U₀ EE → ∀ (Q : Clos ρ M U₀ EE) (ex : Q.Ext), S.Big → ρ.HasGeo → ex.core.Fib → IsOpen {z : M.Z | S.TT M z = ⊥} ∧ (∀ w : Q.P.left, IsClosed ({w} : Set Q.P.left) → S.TT M (Q.P.hom w) = ⊥ → w ∈ Q.G) ∧ ∀ z : M.Z, IsClosed ({z} : Set M.Z) → S.TT M z ≠ ⊥ → ∃ (p : ℕ) (_ : Fact p.Prime) (y : Sp (GlobalTheory.ZJ.OO p) ⟶ ex.core.Z) (τ : ex.core.Test y), y (GlobalTheory.ZJ.cPt p) = z ∧ ¬ IsProper (pullback.snd τ.H.hom (GlobalTheory.ZJ.rPt p ≫ spMap τ.j)) := by
  intro hL o Ω _ _ _ _ S ρ M U₀ EE hB Q ex hbig hgeo _
  refine ⟨isOpen_iff_forall_mem_open.2 fun z hz => ⟨_, fun z' h => ?_, OpenPart.isOpen_supI_subset (S := S) z,
    fun _ h => h⟩, mem_G hB Q, fun z hz hT => ?_⟩
  · exact le_bot_iff.1 ((OpenPart.TT_le_TT h).trans (le_of_eq hz))
  obtain ⟨h1, h2⟩ := GlobalTheory.T.exists_geometricTest_map_classicalPoint hL o Ω S ρ M U₀ EE hB Q hbig hgeo
  obtain ⟨p, hp, y, hy⟩ := h2 z hz
  obtain ⟨y₀, t, c, ⟨tm⟩⟩ := h1 p y hy.2
  obtain ⟨τ, e, he, -⟩ := GlobalTheory.T.exists_uniformisationTest_of_geometricTest hL o Ω S ρ M U₀ EE hB Q ex p y y₀ t c tm hbig
  refine ⟨p, hp, y, τ, hy.1, fun hpr => hT ?_⟩
  have : IsProper t.mod.Φ.G.hom := by
    rw [← he] at hpr
    exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).1 hpr
  have h0 := char_eq_zero_of_isProper t.mod.Φ.E t.mod.Φ.G t.mod.Φ.D
  obtain ⟨e', -⟩ := t.mt
  have hk : t.τ.yy.ker = ⊤ := by
    refine top_unique fun a _ => ?_
    obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective (t.τ.yy a)
    have : α = 0 := (e'.trans t.mod.xe.symm).map_eq_zero_iff.1 (h0 _)
    rw [AddMonoidHom.mem_ker, ← hα, this]
    rfl
  rw [ThetaSys.TT, hB.atTest z p y y₀ t.τ hy c.at_, hk, perp_top_eq_bot]
end GlobalTheory.ZH.AbelianLocus
