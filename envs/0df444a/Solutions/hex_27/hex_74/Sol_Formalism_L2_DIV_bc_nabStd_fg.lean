-- Prove2me | solution 1 for Formalism.L2.DIV.bc_nabStd_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:48:10.202283+00:00
-- url     : https://prove2.me/submissions/74d651bd-053c-460e-a362-8d136c85bfb2

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_18.hex_1b.Thm_Formalism_L2_DIV_nb_tensorLat_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (K : Type) [Field K] [NumberField K] (lam : ι → DomWeight n) : (nabStd K lam).FG := by
  classical
  let S : ι → Set (MvPolynomial (Fin n × Fin n) K) := fun τ =>
    Set.range fun m => toK K _ ((Formalism.GradedWeylDivisibility.sSBasis (𝓞 K) n n (lam τ).natW).choose m)
  have h : (fun τ => (nablaSq (𝓞 K) n (lam τ)).map (toK K _)) = fun τ => Submodule.span (𝓞 K) (S τ) := by
    funext τ
    unfold nablaSq
    rw [← (Formalism.GradedWeylDivisibility.sSBasis (𝓞 K) n n (lam τ).natW).choose_spec.1.2.1, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [nabStd, h, nb_tensorLat_span]
  apply Submodule.fg_span
  have hS : ∀ τ, (S τ).Finite := fun τ =>
    haveI : Finite (Formalism.GradedWeylDivisibility.ssIdx n n (lam τ).natW) := (Formalism.GradedWeylDivisibility.sSIdxFinite n n _).to_subtype
    Set.finite_range _
  have : nbGen S = (fun f => ten f) '' Set.pi Set.univ S := by
    ext P
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, fun τ _ => hf τ, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, fun τ => hf τ (Set.mem_univ τ), rfl⟩
  rw [this]
  exact (Set.Finite.pi fun τ => hS τ).image _
end Formalism.L2.DIV
