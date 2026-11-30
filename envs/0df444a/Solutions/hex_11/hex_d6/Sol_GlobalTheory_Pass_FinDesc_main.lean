-- Prove2me | solution 1 for GlobalTheory.Pass.FinDesc.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:18:58.301491+00:00
-- url     : https://prove2.me/submissions/95ab56ed-1fcc-47ea-a4cd-25492fd8d92c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Theorems.hex_c2.hex_9c.Thm_GlobalTheory_Pass_FinDesc_cocycle_of_inj
import Theorems.hex_2d.hex_25.Thm_GlobalTheory_Pass_FinDesc_split_of_closure
import Theorems.hex_54.hex_40.Thm_GlobalTheory_Pass_FinDesc_actVB_congr
import Theorems.hex_b6.hex_1c.Thm_GlobalTheory_Pass_FinDesc_descend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.FinDesc
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module TensorProduct GlobalTheory.Pass
namespace GlobalTheory.Pass.FinDesc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K K' LL : FinExt l) (h : K.1 ≤ K'.1), (GKin h).Normal → (GKin h).FiniteIndex → (∀ (A₀ A₁ A₂ : GRep ↥(GK K') ℚ_[l] ↥LL.1 ↥(OL LL)) (ι : A₀.V →ₗ[↥LL.1] A₁.V) (π : A₁.V →ₗ[↥LL.1] A₂.V), (∀ g x, ι (A₀.ρ g x) = A₁.ρ g (ι x)) → (∀ g x, π (A₁.ρ g x) = A₂.ρ g (π x)) → Function.Injective ι → Function.Surjective π → LinearMap.range ι = LinearMap.ker π → IsCrys (P.PD K') A₁.ρ → IsCrys (P.PD K') A₀.ρ ∧ IsCrys (P.PD K') A₂.ρ) → ∀ (A W : GRep ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (j : W.V →ₗ[↥LL.1] A.V), Function.Injective j → (∀ g v, j (W.ρ g v) = A.ρ g (j v)) → IsCrys (P.PD K') (A.ρ.comp (Subgroup.inclusion (GK_le h))) → ∀ (x : A.V) (f : ↥(GK K) → W.V), (∀ g, j (f g) = A.ρ g x - x) → f ∈ finiteCocycles (P.PD K) W.ρ := by
  intro l _ P K K' LL h _ hF hcl A W j hj he hA x f hf
  have hZ := cocycle_of_inj A W j hj he x f hf
  refine ⟨hZ, ?_⟩
  have hi : Continuous (Subgroup.inclusion (GK_le h)) := continuous_inclusion (GK_le h)
  let ρ' : Representation ↥LL.1 ↥(GK K') W.V := W.ρ.comp (Subgroup.inclusion (GK_le h))
  obtain ⟨y', hy⟩ : ∃ y : W.V ⊗[ℚ_[l]] P.R.B, ∀ g, f (Subgroup.inclusion (GK_le h) g) ⊗ₜ[ℚ_[l]] (1 : P.R.B) =
      actVB (P.PD K') ρ' g y - y :=
    split_of_closure (P.PD K') hcl (resG _ hi A) (resG _ hi W) j hj (fun g v => he _ v) hA x
      (fun g => f (Subgroup.inclusion (GK_le h) g)) (fun g => hf _)
  have hact : ∀ (g : ↥(GK K')) (z : W.V ⊗[ℚ_[l]] P.R.B), actVB (P.PD K') ρ' g z =
      actVB (P.PD K) W.ρ (Subgroup.inclusion (GK_le h) g) z := by
    intro g z
    exact actVB_congr (P.PD K') (P.PD K) ρ' W.ρ g _ rfl
      (fun b => (P.PD_actB K' g b).trans (P.PD_actB K (Subgroup.inclusion (GK_le h) g) b).symm) z
  haveI : CharZero ↥LL.1 := algebraRat.charZero _
  exact descend (P.PD K) (GKin h) W.ρ f hZ.2 y' fun g hg => (hy ⟨g.1, hg⟩).trans (congrArg (· - y') (hact ⟨g.1, hg⟩ y'))
end GlobalTheory.Pass.FinDesc
