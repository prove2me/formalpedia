-- Prove2me | Definitions.hex_fe.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDApply
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDApply
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T09:52:55.660227+00:00
-- url     : https://prove2.me/theorems/fe5c9340-52f5-5963-84a4-b4f3648a0062
-- title:
--   Cech DApply
-- statement:
--   Definitions and structural lemmas for Cech DApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDApply.lean

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w w'
namespace GlobalTheory.CompanionTheory.CechOne
variable {R : Type} [CommRing R]
section Tic
variable {K : DCx.{w} R} {E : Cx.{w'} R} (e : DCx.AugRow E K) {a : ℕ}
def LowB (q : ℕ) : Prop :=
  (∀ p (b : K.X (p + 1) q), b ∈ (K.col (p + 1)).B q → K.dh (p + 1) q b = 0 →
    ∃ b' ∈ (K.col p).B q, K.dh p q b' = b) ∧
  (∀ b : K.X 0 q, b ∈ (K.col 0).B q → K.dh 0 q b = 0 → ∃ z ∈ E.B q, e.ε q z = b)
end Tic
variable {ι : Type} [DecidableEq ι]
theorem cech_d_apply (P : PM.{w} R ι) (p : ℕ) (x : P.cech.X p) (t : Fin (p + 2) → ι) :
    P.cech.d p x t = ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • P.res (ent_comp t k.succAbove) (x (t ∘ k.succAbove)) := by
  rw [Cos.d_apply, Finset.sum_apply]
  rfl
theorem d_aug (P : PM.{w} R ι) (x : P.M ∅) : P.cech.d 0 (P.aug x) = 0 := by
  funext t
  rw [cech_d_apply, Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • P.res _ (P.res _ x) + (-1 : ℤ) ^ 1 • P.res _ (P.res _ x) = 0
  rw [P.res_comp, P.res_comp]
  simp
variable (A : Sy.{w} R ι)
abbrev dcx : DCx.{w} R where
  X p q := (A.term q).cech.X p
  dh p q := (A.term q).cech.d p
  dv p q := LinearMap.pi fun i => ((A.K (ent i)).d q).comp (LinearMap.proj i)
  hh p q := (A.term q).cech.dd p
  vv p q x := by
    funext i
    exact (A.K (ent i)).dd q (x i)
  hv p q x := by
    funext t
    rw [cech_d_apply]
    change _ = (A.K (ent t)).d q ((A.term q).cech.d p x t)
    rw [cech_d_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul]
    exact congrArg _ ((A.res _).comm q _).symm
def aug : DCx.AugRow (A.K ∅) (dcx A) where
  ε q := (A.term q).aug
  hε q x := d_aug (A.term q) x
  comm q x := by
    funext i
    exact (A.res _).comm q x
end GlobalTheory.CompanionTheory.CechOne
end


