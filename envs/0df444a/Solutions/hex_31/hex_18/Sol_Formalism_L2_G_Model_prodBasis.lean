-- Prove2me | solution 1 for Formalism.L2.G.Model.prodBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:19:09.919584+00:00
-- url     : https://prove2.me/submissions/59b4d732-0080-423f-b414-570b8705c313

import Definitions.hex_85.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideDef
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
import Theorems.hex_97.hex_b0.Thm_Formalism_GradedWeylDivisibility_tensorBasis
import Theorems.hex_06.hex_f9.Thm_Formalism_MainNotions_G_LatticeSystems_jr_KK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {Kf : Type} [Field Kf] {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (V : S → Submodule Kf (MvPolynomial (Fin k × Fin n) Kf)) {I : S → Type}
    (b : ∀ s, Module.Basis (I s) Kf (V s)) :
    ∃ x : Module.Basis (∀ s, I s) Kf (tensorLat Kf Kf V),
      ∀ i, ((x i : tensorLat Kf Kf V) : MvPolynomial (S × (Fin k × Fin n)) Kf) =
        ∏ s, blockEmb Kf s ((b s (i s) : V s) : MvPolynomial (Fin k × Fin n) Kf) := by
  have hKK : IsFractionRing Kf Kf := jr_KK Kf
  have hLI : ∀ s, LinearIndependent Kf (fun i => ((b s i : V s) : MvPolynomial (Fin k × Fin n) Kf)) :=
    fun s => (b s).linearIndependent.map' (V s).subtype (Submodule.ker_subtype _)
  have hsp : ∀ s, Submodule.span Kf
      (Set.range fun i => ((b s i : V s) : MvPolynomial (Fin k × Fin n) Kf)) = V s := by
    intro s
    have : (Set.range fun i => ((b s i : V s) : MvPolynomial (Fin k × Fin n) Kf)) =
        (V s).subtype '' Set.range (b s) := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, (b s).span_eq, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨kL, kS⟩ := tensorBasis Kf Kf S k n I V _ hLI hsp
  refine ⟨(Module.Basis.span kL).map (LinearEquiv.ofEq _ _ kS), fun i => ?_⟩
  show (((LinearEquiv.ofEq _ _ kS) (Module.Basis.span kL i) : tensorLat Kf Kf V) :
    MvPolynomial (S × (Fin k × Fin n)) Kf) = _
  rw [LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val (Module.Basis.span_apply kL i)
end Formalism.L2.G.Model
