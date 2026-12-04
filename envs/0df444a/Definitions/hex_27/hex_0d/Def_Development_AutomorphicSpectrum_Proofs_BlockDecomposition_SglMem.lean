-- Prove2me | Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:22:04.365238+00:00
-- url     : https://prove2.me/theorems/270d511f-da52-53ce-92a2-b67748c6dfd0
-- title:
--   Sgl Mem
-- statement:
--   Definitions and structural lemmas for Sgl Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Theorems.hex_bc.hex_f9.Thm_CrystallineSemistableComparison_P_rel
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr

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
namespace GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
section Abs
variable {K : DCx.{w} R}
def Vn (K : DCx.{w} R) (t : ℕ) (x : ∀ p q, K.X p q) : Prop := ∀ p q, t ≤ q → x p q = 0
def Pv (K : DCx.{w} R) (n : ℕ) (x : ∀ p q, K.X p q) : Prop := ∀ p q, p + q + 1 ≠ n → x p q = 0
end Abs
section App
variable {ι : Type} [DecidableEq ι]
theorem ent_ne {n : ℕ} (i : Fin (n + 1) → ι) : (ent i).Nonempty := ⟨i 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
abbrev colK (A : Sy.{w} R ι) (p : ℕ) : Cx.{w} R where
  X q := ∀ i : Fin (p + 1) → ι, (A.K (ent i)).X q
  d q := LinearMap.pi fun i => ((A.K (ent i)).d q).comp (LinearMap.proj i)
  dd q x := by
    funext i
    exact (A.K (ent i)).dd q (x i)
abbrev cc (A : Sy.{w} R ι) : CosCx.{w} R where
  K p := colK A p
  δ p k := ⟨fun q => (A.term q).cech.δ p k, fun q x => by
    funext t
    exact (A.res (ent_comp t k.succAbove)).comm q (x (t ∘ k.succAbove))⟩
  rel p j i q x := (A.term q).cech.rel p j i x
def augR (A : Sy.{w} R ι) (h : A.Desc) : DCx.AugRow (A.K ∅) (cc A).dcx where
  ε q := (A.term q).aug
  hε q x := (h q).1 x
  comm q x := by
    funext i
    exact (A.res (Finset.empty_subset _)).comm q x
def hm {A : Sy.{w} R ι} {B : Sy.{w'} R ι} (m : A.Hom B) : DCx.Hom (cc A).dcx (cc B).dcx (RingHom.id R) where
  f p q := LinearMap.pi fun i => ((m.φ (ent i)).f q).comp (LinearMap.proj i)
  ch p q x := by
    change ((cc B).cos q).d p _ = _
    change _ = (LinearMap.pi fun i => ((m.φ (ent i)).f q).comp (LinearMap.proj i)) (((cc A).cos q).d p x)
    rw [Cos.d_apply, Cos.d_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul]
    congr 1
    funext t
    exact (m.nat (ent_comp t k.succAbove) q (x (t ∘ k.succAbove))).symm
  cv p q x := by
    funext i
    exact (m.φ (ent i)).comm q (x i)
def cl (A : Sy.{w} R ι) (a p : ℕ) (x : (colK A p).X a) (hx : ∀ i, (A.K (ent i)).d a (x i) = 0) : (A.coh a).cech.X p :=
  fun i => (A.K (ent i)).cls (x i) (hx i)
end App
section Fin
variable {ι : Type} [DecidableEq ι]
def sc {A : Sy.{w} R ι} {B : Sy.{w'} R ι} {a : ℕ} (σ : ∀ S : Finset ι, S.Nonempty → ((B.K S).H a →ₗ[R] (A.K S).H a)) (p : ℕ)
    (g : (B.coh a).cech.X p) : (A.coh a).cech.X p := fun i => σ (ent i) (ent_ne i) (g i)
end Fin
end GlobalTheory.CompanionTheory.OneSurjC


