-- Prove2me | solution 1 for GlobalTheory.CoverCharacter.psi_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:30.761594+00:00
-- url     : https://prove2.me/submissions/40e9f0d4-10a7-4b3f-83be-f7ae55f4a8ae

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Theorems.hex_09.hex_b4.Thm_GlobalTheory_CoverCharacter_exists_sim_inducing
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_78.hex_cb.Thm_GlobalTheory_LevelActionLaws_exists_levAut
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_33.hex_6a.Thm_GlobalTheory_exists_unique_frMove
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
open GlobalTheory GlobalTheory.CoverCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace GlobalTheory.CoverCharacter
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), 1 ≤ Dw.p + Dw.q → d.IsLev → d.l₂.A = 1 → ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra d.c₂.F k], Nonempty (FrPt d.Xo₂ d.c₂ k) → ∀ ψ ψ' : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ, d.PsiTie ψ → d.PsiTie ψ' → ψ = ψ' := by
  intro E _ _ _ H Dw l Xo c n d hpq hlev hA K _ _ _ ⟨y⟩ ψ ψ' h h'
  obtain ⟨hd, hM, hp, hI, -, -, -, -, hne⟩ := hlev
  ext k
  obtain ⟨g, hg, hk⟩ := exists_sim_inducing Dw hpq l d.l₂ d.pd d.I hd hM hp hI hA k
  obtain ⟨ρ, hρ⟩ := GlobalTheory.LevelActionLaws.exists_levAut hpq d.Xo₂ g hg.1
  obtain ⟨hs, ν, -⟩ := id hρ
  obtain ⟨y', hy'⟩ := (GlobalTheory.exists_unique_frMove E H Dw d.l₂ d.Xo₂ d.c₂ ρ.hom ν hs K y).1
  have hgA : ∀ a, Dw.ModN d.l₂.A (g.f d.l₂.A a - a) := fun a => ⟨g.f d.l₂.A a - a, by rw [hA, one_smul]⟩
  have e1 := h k g ρ hg hgA hρ hk K y y' hy'.1
  have e2 := h' k g ρ hg hgA hρ hk K y y' hy'.1
  have e3 := mul_right_cancel₀ (hne K y) (e1.symm.trans e2)
  have e4 := d.eF.injective ((algebraMap d.c₂.F K).injective e3)
  rw [e4]
end GlobalTheory.CoverCharacter
