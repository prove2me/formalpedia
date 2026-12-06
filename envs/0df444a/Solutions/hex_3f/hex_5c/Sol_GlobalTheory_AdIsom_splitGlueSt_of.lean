-- Prove2me | solution 1 for GlobalTheory.AdIsom.splitGlueSt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:10.21977+00:00
-- url     : https://prove2.me/submissions/c6d93657-a4c3-41d9-8b7c-9d1c428a8130

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_f0.hex_10.Thm_GlobalTheory_AdIsom_sameAt_of_smul_eq
import Theorems.hex_d0.hex_df.Thm_GlobalTheory_AdIsom_eq_of_sameAt
import Theorems.hex_34.hex_ff.Thm_GlobalTheory_AdIsom_SameAt_symm
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_AdIsom_SameAt_conj
import Theorems.hex_de.hex_b4.Thm_GlobalTheory_AdIsom_sameAt_of_isBasisAt
import Theorems.hex_f6.hex_29.Thm_GlobalTheory_AdIsom_isBasisAt_lat
import Theorems.hex_0d.hex_94.Thm_GlobalTheory_AdIsom_exists_orth_mix
import Theorems.hex_aa.hex_56.Thm_GlobalTheory_AdIsom_isSelfDualC_of_orth
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a9.hex_fe.Thm_GlobalTheory_AdIsom_exists_orth
import Theorems.hex_70.hex_58.Thm_GlobalTheory_AdelicOrthFrame_exists_orth
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_8a.hex_ff.Thm_GlobalTheory_IdemSupport_eq_or_eq_cP
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
namespace GlobalTheory.AdIsom
theorem _root_.solution (D : D7) (hloc : ∀ (n : ℕ) (Λ Λ' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)), Λ.FG → Λ'.FG →
    ∀ v : HeightOneSpectrum (𝓞 D.host.F), Formalism.L2.Herm.locL v Λ = Formalism.L2.Herm.locL v Λ' ↔
      ∀ Q : Pl D.host.E, Q.under (𝓞 D.host.F) = v → SameAt Q Λ Λ') : SplitGlueSt D := by
  intro V Λ₀ h₀ S hS B hB
  obtain ⟨β₀, rfl, g₀⟩ := exists_orth h₀
  obtain ⟨β, h1, h2, h3⟩ := exists_orth_mix β₀ g₀ hS B hB
  have hβ := isSelfDualC_of_orth h1
  have hb : ∀ w ∈ S, IsBasisAt V w (lat β) (B w) := fun w hw => h2 w hw ▸ isBasisAt_lat w β
  refine ⟨lat β, ⟨hβ, hb, fun v hv => (hloc _ _ _ hβ.1.fg h₀.1.fg v).2 fun Q hQ =>
    sameAt_of_smul_eq (h3 Q (fun h => hv Q h hQ) fun h => hv _ h ((GlobalTheory.IdemSupport.under_cP Q).trans hQ))⟩, ?_⟩
  rintro Λ ⟨a1, a2, a3⟩
  refine eq_of_sameAt a1.1 hβ.1 fun Q => ?_
  by_cases hQ : Q ∈ S
  · exact sameAt_of_isBasisAt (a2 Q hQ) (hb Q hQ)
  by_cases hQ' : cP Q ∈ S
  · exact SameAt.conj a1 hβ (sameAt_of_isBasisAt (a2 _ hQ') (hb _ hQ'))
  · have := (hloc _ _ _ a1.1.fg h₀.1.fg _).1 (a3 (Q.under (𝓞 D.host.F)) fun w hw e => by
      rcases GlobalTheory.IdemSupport.eq_or_eq_cP e with rfl | rfl
      · exact hQ hw
      · exact hQ' hw) Q rfl
    exact fun y => (this y).trans (sameAt_of_smul_eq (h3 Q hQ hQ') y).symm
end GlobalTheory.AdIsom
