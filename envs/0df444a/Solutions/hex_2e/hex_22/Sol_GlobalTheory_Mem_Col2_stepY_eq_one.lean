-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.stepY_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:00:34.267299+00:00
-- url     : https://prove2.me/submissions/c922136b-77c6-4d2f-90e5-323ff355300a

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_2b.hex_4c.Thm_Formalism_L2_Col_DecoSet_eq_one_of_fst_eq_one
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (b : β) (g : (stepY ST y β Λ Θ pref).G b) (p : (stepY ST y β Λ Θ pref).D b) (h : g • p = p)
    (h1 : g.1 = 1) : g = 1 := by
  have h2 : ((g.1, g.2.1.1) : UF X.E n × GLG X.E n SG) • p.1.1.deco = p.1.1.deco := congrArg (fun q => q.1.1.deco) h
  have h3 := DecoSet.eq_one_of_fst_eq_one _ h2 h1
  refine Prod.ext h1 (Prod.ext (Subtype.ext (congrArg Prod.snd h3)) (Subtype.ext (funext fun P => ?_)))
  have h4 : g.1.1 * p.1.1.fr P * ((g.2.2.1 P)⁻¹).1 = p.1.1.fr P := congrArg (fun q => q.1.1.fr P) h
  rw [h1, OneMemClass.coe_one, one_mul, mul_eq_left] at h4
  exact inv_eq_one.1 (Subtype.ext h4)
end GlobalTheory.Mem.Col2
