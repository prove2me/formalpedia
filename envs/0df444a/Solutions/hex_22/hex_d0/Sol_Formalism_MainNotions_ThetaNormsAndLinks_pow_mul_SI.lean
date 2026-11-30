-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.pow_mul_SI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:20:22.513546+00:00
-- url     : https://prove2.me/submissions/413d513b-6f3f-4975-b385-08359b9bb837

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_e5.hex_99.Thm_Formalism_MainNotions_ThetaNormsAndLinks_SI_mul
import Theorems.hex_80.hex_98.Thm_Formalism_MainNotions_ThetaNormsAndLinks_emb_HomI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (W : WeightAlgebra.PJ D B P j)
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution {w w' : WeightFamilies.Wt D j} {N : Submodule (𝓞 B.KO) (B.Cusp j w)}
    {N' : Submodule (𝓞 B.KO) (B.Cusp j w')} (hN : N ≤ B.Mlat j w) (hN' : N' ≤ B.Mlat j w') (n : ℕ) :
    ∀ f ∈ W.emb w N ^ n * W.emb w' N', f ∈ SI W := by
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, one_mul] at hf
    exact AddSubmonoid.subset_closure (emb_HomI W hN' hf)
  | succ n ih =>
    intro f hf
    rw [pow_succ', mul_assoc] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem a ha g hg => exact SI_mul W (emb_HomI W hN ha) (ih g hg)
    | add x _ y _ hx hy => exact add_mem hx hy
end Formalism.MainNotions.ThetaNormsAndLinks
