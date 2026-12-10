-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.change_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:06:51.842192+00:00
-- url     : https://prove2.me/submissions/52f16c6c-8595-4755-b661-0c53166283b6

import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_c4.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_CoefficientMapSurjective
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
import Theorems.hex_4d.hex_9b.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_col_mem_of_isLocBasis
import Theorems.hex_f5.hex_dd.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_embT_mem_Ow
import Theorems.hex_16.hex_2f.Thm_Formalism_HermitianLattices_Ext_L3_IdealNormInequalities_resChar_prime
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_66.hex_67.Thm_PI_UnitaryGroupMassFormula_UJClassMass_resChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
variable (D : Formalism.BasicNotions.D7)
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution (w : D.what₂.places.Pl) (τ : D.what₂.Tau) {n : ℕ} {L : Set (Fin n → D.host.E)}
    {B B₂ : GL (Fin n) D.host.E} (hB : Formalism.L2.Forms.IsLocBasis (D.what₂.places.resChar w) L B)
    (hB₂ : Formalism.L2.Forms.IsLocBasis (D.what₂.places.resChar w) L B₂) (a b : Fin n) :
    Formalism.L2.Forms.atInf (Formalism.L2.Forms.embT D) ((B₂⁻¹ * B : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) τ a b ∈
      Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_Ow D w := by
  have : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
  obtain ⟨s, hs, hx⟩ := col_mem_of_isLocBasis (D.what₂.places.resChar w) hB b
  obtain ⟨s', hs', h⟩ := (hB₂ _).1 ⟨s, hs, hx⟩
  have e : (((B₂⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
      fun r => (B : Matrix (Fin n) (Fin n) D.host.E) r b) a =
      ((B₂⁻¹ * B : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) a b := by
    rw [Units.val_mul]; rfl
  have h2 := embT_mem_Ow D w τ _ s' hs' (h a)
  rw [e] at h2
  exact h2
end Formalism.L2.GlobalTheoryTheory.ColValS
