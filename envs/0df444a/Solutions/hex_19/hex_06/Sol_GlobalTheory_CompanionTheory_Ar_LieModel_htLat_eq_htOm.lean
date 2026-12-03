-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieModel.htLat_eq_htOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:47:18.246077+00:00
-- url     : https://prove2.me/submissions/8d4c75da-88e1-48a0-a40b-c0bea537c82f

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_e5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCharacterSectionStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Theorems.hex_5a.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_hk_stalk
import Theorems.hex_2d.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_lift_sec
import Theorems.hex_1c.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_form_mem_omLat
import Theorems.hex_f2.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_core_le
import Theorems.hex_8c.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_core_ge
import Theorems.hex_be.hex_65.Thm_GlobalTheory_T_exists_stalk_fraction_of_generic
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieModel
open GlobalTheory.CompanionTheory.Ar.HTTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.LieModel
theorem _root_.solution [IsCommMonObj G] [IsSeparated G.hom] (hξ : IsCptGen ξ) (M : LieModel G ξ E) (L : LB G.left)
    {N : ℕ} (hN : N ≠ 0) (hfull : FullTorsion G ξ N) {e : (Over.mk ξ ⟶ G) → (Over.mk ξ ⟶ G) → Ωˣ}
    (hw : GenWeil G L ξ N e) (p : Cpt ξ) [IsIntegrallyClosed (X.presheaf.stalk p.1)]
    [IsNoetherianRing (X.presheaf.stalk p.1)]
    (hΓ : ∃ (_ : IsDomain (X.presheaf.stalk p.1)) (T : Type) (_ : CommGroup T)
      (Γ' : QFGroup (X.presheaf.stalk p.1) T) (i : Γ'.G.left ⟶ G.left),
      Γ'.IsTorsionAlong G (X.fromSpecStalk p.1) N i) :
    M.htLat N p = M.htOm L N p := by
  obtain ⟨hd, T, _, Γ', i, htor⟩ := hΓ
  have hd' : IsDomain (X.presheaf.stalk p.1) := hd
  apply le_antisymm
  · refine Submodule.span_le.2 fun w h => ?_
    obtain ⟨y, hy, W, f, hW, hA, hB⟩ := core_le (hξ.inj p) (hk_stalk ξ p) M hw (q := p.1) hfull w
      (fun hd₁ T₁ _ Γ₁ i₁ h₁ s => lift_sec p.1 Γ₁ N i₁ h₁ s) h
    refine Submodule.subset_span ⟨y, hy, form_mem_omLat M N p w h, W, f, hW, hA, fun e' v hv h' => ?_⟩
    obtain ⟨r, hr⟩ := hB e' v hv.1 hv.2 h'
    exact ⟨genMap ξ p r, ⟨r, rfl⟩, hr⟩
  · refine Submodule.span_le.2 ?_
    rintro w ⟨y, hy, hom, W, f, hW, hA, hB⟩
    refine Submodule.subset_span (core_ge (hξ.inj p) (hk_stalk ξ p) M hw (q := p.1) hN (GlobalTheory.T.exists_stalk_fraction_of_generic ξ hξ p) Γ' i htor hy
      Scheme.fromSpecStalk_closedPoint hW hA (fun e' v a b h' => ?_) (fun e' v a b => hom e' (Submodule.subset_span ⟨v, a, b⟩)))
    obtain ⟨_, ⟨r', rfl⟩, hr⟩ := hB e' v ⟨a, b⟩ h'
    exact ⟨r', hr⟩
end GlobalTheory.CompanionTheory.Ar.LieModel
