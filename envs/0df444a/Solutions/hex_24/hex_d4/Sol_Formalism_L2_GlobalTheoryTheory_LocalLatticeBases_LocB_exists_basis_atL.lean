-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_basis_atL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:04:51.472918+00:00
-- url     : https://prove2.me/submissions/2f8ec984-a521-4fd6-8476-0d7445e3c085

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_85.hex_d8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_rl_pid
import Theorems.hex_b3.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_atL_fg
import Theorems.hex_ea.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_span_atL
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
variable (V : Type) [AddCommGroup V] [Module K V]
attribute [local instance] rlModule
variable {V} [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
theorem _root_.solution {A : Submodule (𝓞 K) V} (hfg : A.FG)
    (hsp : Submodule.span K (A : Set V) = ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι (Rl l K) (atL l K A)) (bK : Module.Basis ι K V),
      ∀ i, bK i = (b i : V) := by
  have := rl_pid l K
  have : Module.Finite (Rl l K) (atL l K A) := Module.Finite.iff_fg.2 (atL_fg l K hfg)
  have : Module.Free (Rl l K) (atL l K A) := inferInstance
  let b := Module.Free.chooseBasis (Rl l K) (atL l K A)
  have hli : LinearIndependent (Rl l K) (fun i => ((b i : atL l K A) : V)) :=
    b.linearIndependent.map' (atL l K A).subtype (Submodule.ker_subtype _)
  have hliK : LinearIndependent K (fun i => ((b i : atL l K A) : V)) :=
    (LinearIndependent.iff_fractionRing (Rl l K) K).1 hli
  have hs : Submodule.span (Rl l K) (Set.range fun i => ((b i : atL l K A) : V)) = atL l K A := by
    have h1 : (Set.range fun i => ((b i : atL l K A) : V)) = (atL l K A).subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have key : ∀ S : Set V, Submodule.span (Rl l K) S = atL l K A → Submodule.span K S = ⊤ := fun S hS => by
    rw [← hsp, ← span_atL l K A, ← hS, Submodule.span_span_of_tower]
  exact ⟨_, inferInstance, b, Module.Basis.mk hliK (key _ hs).ge, fun i => Module.Basis.mk_apply _ _ i⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
