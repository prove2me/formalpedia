-- Prove2me | Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
-- name    : Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:48:09.481457+00:00
-- url     : https://prove2.me/theorems/5a12f245-30ac-5bd7-a9ae-8773e4bdc79f
-- title:
--   PHeis FC
-- statement:
--   Definitions and structural lemmas for PHeis FC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.PHeisFC
section Tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
instance isModTopAE : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
instance topRingAE : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
abbrev bA (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E] :
    Module.Basis (Fin (Module.finrank F E)) (AF F) (AF F ⊗[F] E) :=
  Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)
def cE (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E] :
    (AF F ⊗[F] E) ≃L[AF F] (Fin (Module.finrank F E) → AF F) :=
  { (bA F E).equivFun with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap (bA F E).equivFun.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap (bA F E).equivFun.symm.toLinearMap }
instance lcAE : LocallyCompactSpace (AF F ⊗[F] E) :=
  (cE F E).toHomeomorph.isClosedEmbedding.locallyCompactSpace
instance t2AE : T2Space (AF F ⊗[F] E) :=
  T2Space.of_injective_continuous (cE F E).injective (cE F E).continuous
end Tens
section D7
variable {D : D7}
abbrev nE (D : D7) : ℕ := Module.finrank D.host.F D.host.E
def Phi (V W : HSp D) (x : WA V W) : Fin V.rank → Fin W.rank → Fin (nE D) → AF D.host.F :=
  fun i j => cE D.host.F D.host.E (x i j)
def FD (V W : HSp D) : Set (WA V W) := {x | ∀ i j k, Phi V W x i j k ∈ F0 D.host.F}
instance borelWA (V W : HSp D) : BorelSpace (WA V W) := ⟨rfl⟩
instance tagWA (V W : HSp D) : IsTopologicalAddGroup (WA V W) :=
  inferInstanceAs (IsTopologicalAddGroup (Fin V.rank → Fin W.rank → AE D))
instance lcWA (V W : HSp D) : LocallyCompactSpace (WA V W) :=
  inferInstanceAs (LocallyCompactSpace (Fin V.rank → Fin W.rank → AE D))
instance t2WA (V W : HSp D) : T2Space (WA V W) :=
  inferInstanceAs (T2Space (Fin V.rank → Fin W.rank → AE D))
instance measAddWA (V W : HSp D) : MeasurableAdd (WA V W) :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable, fun _ => (continuous_id.add continuous_const).measurable⟩
end D7
end Formalism.IndefR.PHeisFC
end


