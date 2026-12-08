-- Prove2me | solution 4 for PositivityTheory.Rg.Rs.SliceFrobeniusReciprocity.frobFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:55:13.174676+00:00
-- url     : https://prove2.me/submissions/58b369c6-2026-4e32-becc-173fd594f378

import Definitions.hex_b8.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
import Definitions.hex_75.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_FrobRecipHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.PRep
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.SliceFrobeniusReciprocity
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N c : ℕ} {n : Fin c → ℕ} {h : ∑ i, n i = N} {σ' : SmIrr (GL (Fin N) k)} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (∀ i, GL (Fin (n i)) k) W} {ℓ : σ'.V →ₗ[ℂ] W}
theorem solution (hℓ : ∀ (p : parab k (stdBlocks n h)) (v : σ'.V),
      ℓ (σ'.ρ p v) = ρ (leviProj k (stdBlocks n h) p) (ℓ v)) (v : σ'.V) (g : GL (Fin N) k) :
    (frobFun hℓ v).1.1 g = ℓ (σ'.ρ g v) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold frobFun; first | rfl | simp_all | ring | omega | grind | aesop)
