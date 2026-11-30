-- Prove2me | Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:22:31.378428+00:00
-- url     : https://prove2.me/theorems/9d928a7b-3ea6-5301-93d0-2d15426483f7
-- title:
--   Is Unitarisable Cast
-- statement:
--   Definitions and structural lemmas for Is Unitarisable Cast, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/IsUnitarisableCast.lean

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
namespace PositivityTheory.RgUd.Prod.Asm
section Tw
variable {G M V W Z : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]
def twHom {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (N : Subgroup G) (θ : N →* ℂˣ) (s : M →* G)
    (hs : ∀ (m : M) (n : N), ∃ h : s m * (n : G) * (s m)⁻¹ ∈ N, θ ⟨_, h⟩ = θ n) (f : ρ.IntertwiningMap σ) :
    (twAct ρ N θ s hs).IntertwiningMap (twAct σ N θ s hs) where
  toLinearMap := twMap ρ σ N θ f.toLinearMap (fun g v => LinearMap.congr_fun (f.isIntertwining' g) v)
  isIntertwining' m := by
    apply Submodule.linearMap_qext
    ext v
    exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (f.isIntertwining' (s m)) v)
end Tw
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def phiHom (ψ : AddChar k Circle) {n : ℕ} {τ τ' : MRep k (n + 1)} (f : τ.ρ.IntertwiningMap τ'.ρ) :
    (MRep.phiM k ψ τ).ρ.IntertwiningMap (MRep.phiM k ψ τ').ρ :=
  twHom (MirUin k (n + 1)) (mirChar k ψ n) ((levi k (n + 1)).comp (Mir k n).subtype) (levi_stab ψ n) f
def iterHom (ψ : AddChar k Circle) : (j : ℕ) → {n : ℕ} → {τ τ' : MRep k (n + j)} → τ.ρ.IntertwiningMap τ'.ρ →
    (iterPhi k ψ j τ).ρ.IntertwiningMap (iterPhi k ψ j τ').ρ
  | 0, _, _, _, f => f
  | j + 1, _, _, _, f => iterHom ψ j (phiHom ψ f)
def resHom {m : ℕ} {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {π : Representation ℂ (GL (Fin (m + 1)) k) X} {σ : Representation ℂ (GL (Fin (m + 1)) k) Y}
    (f : π.IntertwiningMap σ) : (resM k π).ρ.IntertwiningMap (resM k σ).ρ where
  toLinearMap := f.toLinearMap
  isIntertwining' g := f.isIntertwining' g
def dHom (ψ : AddChar k Circle) : (j : ℕ) → {n : ℕ} → {A B : GRep k (n + j)} → A.ρ.IntertwiningMap B.ρ →
    (derivB ψ j A).ρ.IntertwiningMap (derivB ψ j B).ρ
  | 0, _, _, _, f => f
  | j + 1, n, _, _, f => twHom (MirUin k n) 1 (levi k n) (levi_normalises n) (iterHom ψ j (resHom f))
section Cast
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def castHom {a b : ℕ} (e : a = b) {X Y : GRep k a} (f : X.ρ.IntertwiningMap Y.ρ) :
    (X.cast e).ρ.IntertwiningMap (Y.cast e).ρ := by
  subst e; exact f
def DM (ψ : AddChar k Circle) (j : ℕ) {N n : ℕ} (e : N = n + j) {X Y : GRep k N} (f : X.ρ.IntertwiningMap Y.ρ) :
    (derivB ψ j (X.cast e)).ρ.IntertwiningMap (derivB ψ j (Y.cast e)).ρ :=
  dHom ψ j (castHom e f)
def ND (ψ : AddChar k Circle) {N : ℕ} (X : GRep k N) (j : ℕ) : Prop :=
  ∃ (n : ℕ) (e : N = n + j), Nontrivial (derivB ψ j (X.cast e)).V
def subG {N : ℕ} {X : GRep k N} (S : Subrepresentation X.ρ) : GRep k N := ⟨S.toSubmodule, S.toRepresentation⟩
end Cast
end PositivityTheory.RgUd.Prod.Asm


