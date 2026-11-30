-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.whitImg_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:27:10.79731+00:00
-- url     : https://prove2.me/submissions/ce69994f-e922-41fc-8d17-8bdc41d34ede

import Mathlib
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {X : Type} [AddCommGroup X] [Module ℂ X]
namespace GlobalTheory.CompanionTheory.BZNuPair
theorem _root_.solution (ψ : AddChar k Circle) (d : Fin 2 → ℕ) (J : Representation ℂ (Levi k fun a => Fin (d a)) X)
    {T T' : Subrepresentation J} (h : T' ≤ T) : whitImg ψ d J T' ≤ whitImg ψ d J T :=
  Submodule.map_mono (f := (whitKer ψ d J).mkQ) h
end GlobalTheory.CompanionTheory.BZNuPair
