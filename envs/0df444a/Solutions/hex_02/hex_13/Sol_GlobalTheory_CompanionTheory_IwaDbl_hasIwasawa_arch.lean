-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaDbl.hasIwasawa_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:54:28.725468+00:00
-- url     : https://prove2.me/submissions/a84d41ea-4d8a-46da-9a9c-a9283cf7c3a1

import Mathlib
import Definitions.hex_9e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocGram
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_07.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_CharacterAugmentationSubspaceQuotientActionTop
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsBasisCols
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_ec.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasIwasawaArch
import Theorems.hex_d4.hex_65.Thm_GlobalTheory_Core_Rk_IwArch_hasIwasawa_KArch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDbl
namespace GlobalTheory.CompanionTheory.IwaDbl
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} {σ : E →ₐ[F] E}, IsCMExt F E σ → ∀ {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}, Q = dblGram finSumFinEquiv J → ∀ (w : InfinitePlace F) (b : GL (Fin n) (w.Completion ⊗[F] E)) (ε : Fin n → Bool), locGram σ J b = Matrix.diagonal (fun i => if ε i then 1 else -1) → HasIwasawa σ Q (KArch σ Q w b) := by
  intro F E _ _ _ _ _ n σ hc J Q hQ w b ε hb
  exact GlobalTheory.Core.Rk.IwArch.hasIwasawa_KArch hc hQ w b ε hb
end GlobalTheory.CompanionTheory.IwaDbl
