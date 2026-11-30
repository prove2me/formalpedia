-- Prove2me | solution 1 for GlobalTheory.Mass.Model.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:26.683858+00:00
-- url     : https://prove2.me/submissions/6b24c837-9bd4-4eec-84e9-f6bc8ee5815a

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2a.hex_9e.Thm_GlobalTheory_AdSplit_exists_adele_equiv
import Theorems.hex_65.hex_90.Thm_GlobalTheory_Mass_parts_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
namespace GlobalTheory.Mass.Model
theorem _root_.solution {π : HA (AF F) σ J →* HA (Af F) σ J} (h : IsFinProj σ J π) :
    ∃ s : HA (Af F) σ J → HA (AF F) σ J, Continuous s ∧ ∀ b, π (s b) = b := by
  obtain ⟨e, he, -, hc⟩ := GlobalTheory.AdSplit.exists_adele_equiv F E
  choose s h1 h2 using fun b : HA (Af F) σ J => (parts_spec σ J).2 1 (HA.mat (Af F) σ J b)
  have hm : Continuous (HA.mat (Af F) σ J) := continuous_subtype_val
  refine ⟨fun b => ⟨s b, ((parts_spec σ J).1 _).2 ⟨h1 b ▸ one_mem _, h2 b ▸ b.2⟩⟩, ?_,
    fun b => Subtype.ext ((h _).trans (h2 b))⟩
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · refine continuous_matrix fun i j => (hc.comp ((continuous_const (y := (1 : Matrix (Fin M) (Fin M) _) i j)).prodMk
      ((Units.continuous_val.comp hm).matrix_elem i j))).congr fun b => e.symm_apply_eq.2 (Prod.ext ?_ ?_)
    · exact (congrArg (fun z : GL (Fin M) _ => z.1 i j) (h1 b)).symm.trans (he _).1.symm
    · exact (congrArg (fun z : GL (Fin M) _ => z.1 i j) (h2 b)).symm.trans (he _).2.symm
  · refine continuous_matrix fun i j => (hc.comp ((continuous_const (y := (1 : Matrix (Fin M) (Fin M) _) i j)).prodMk
      ((Units.continuous_coe_inv.comp hm).matrix_elem i j))).congr fun b => e.symm_apply_eq.2 (Prod.ext ?_ ?_)
    · exact (congrArg (fun z : GL (Fin M) _ => (z⁻¹).1 i j) (h1 b)).symm.trans (he _).1.symm
    · exact (congrArg (fun z : GL (Fin M) _ => (z⁻¹).1 i j) (h2 b)).symm.trans (he _).2.symm
end GlobalTheory.Mass.Model
