-- Prove2me | solution 1 for Formalism.L2.Col.baseLb_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:47.351298+00:00
-- url     : https://prove2.me/submissions/ae1d3464-322e-4c1e-94fd-a72576099d60

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_46.hex_80.Thm_Formalism_L2_Col_rlc_dualSet
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_7e.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_smul_Lsh_mem_L


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution {T : ℕ} {pi : 𝓞 E} (hpi : ∀ P ∈ ST, pi ∈ P.asIdeal) (hT : pi * cO E pi = (T : 𝓞 E)) :
    ∀ y ∈ Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST),
      (T : E) • y ∈ baseLb E n ST := by
  intro y hy
  rw [rlc_dualSet] at hy
  have h := (Deco.base_ok (E := E) (n := n) (ST := ST) (SG := ∅)).smul_Lsh_mem_L (pi := pi) (fun P => hpi P.1 P.2) hy
  rw [hT] at h
  have e : ((T : 𝓞 E) • y : Fin n → E) = (T : E) • y := by
    rw [← algebraMap_smul E (T : 𝓞 E) y, map_natCast]
  rw [← e]
  exact h
end Formalism.L2.Col
