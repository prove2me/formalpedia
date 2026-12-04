-- Prove2me | Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:01:20.221743+00:00
-- url     : https://prove2.me/theorems/9f585767-a7e0-5cb0-a5c1-939af087ce20
-- title:
--   Inf At Unip Inv Eq Zero
-- statement:
--   Definitions and structural lemmas for Inf At Unip Inv Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_f1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNcardEntrywiseBoxLe
import Definitions.hex_c8.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdEntrywiseLe
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentMemFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open scoped NumberField.AdeleRing
namespace PositivityTheory.Rg.Rs
namespace count
def box (K : Type) [Field K] [NumberField K] (n : ℕ) (𝒦 : Set (FiniteAdeleRing (𝓞 K) K))
    (T : Fin n → Fin n → ℝ) : Set (GL (Fin n) K) :=
  {γ | ∀ i j, algebraMap K (FiniteAdeleRing (𝓞 K) K) ((γ : Matrix (Fin n) (Fin n) K) i j) ∈ 𝒦 ∧
    ∀ w : InfinitePlace K, w ((γ : Matrix (Fin n) (Fin n) K) i j) ≤ T i j}
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev cen (K : Type) [Field K] [NumberField K] (n : ℕ) : AdelicGLn.AdelicGL K n := An.tor K fun _ : Fin n => (1 : ℝ)
end count
end PositivityTheory.Rg.Rs


