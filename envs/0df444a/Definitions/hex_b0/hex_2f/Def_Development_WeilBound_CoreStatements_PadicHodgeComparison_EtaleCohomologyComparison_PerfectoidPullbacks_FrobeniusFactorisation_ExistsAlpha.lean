-- Prove2me | Definitions.hex_b0.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:52:37.740446+00:00
-- url     : https://prove2.me/theorems/b02fc560-15b8-5f92-ad09-cf1a695e660f
-- title:
--   Exists Alpha
-- statement:
--   Definitions and structural lemmas for Exists Alpha, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/ExistsAlpha.lean

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_bb.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeLimitSystemStatement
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
namespace CrystallineSemistableComparison.Pb.Fa
variable {W A : Type} [CommRing W] [CommRing A] [Algebra W A]
def ev {L T : Type 1} [AddCommGroup L] [Module W L] [AddCommGroup T] [Module A T] (g : L →+ T)
    (hg : ∀ (w : W) y, g (w • y) = algebraMap W A w • g y) : A ⊗[W] L →+ T :=
  TensorProduct.liftAddHom (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun y => a • g y) fun y y' => by rw [map_add, smul_add])
    fun a a' => AddMonoidHom.ext fun y => add_smul a a' (g y)) fun w a y => by
      change (w • a) • g y = a • g (w • y)
      rw [hg, Algebra.smul_def, mul_comm, mul_smul]
theorem ev_tmul {L T : Type 1} [AddCommGroup L] [Module W L] [AddCommGroup T] [Module A T] (g : L →+ T)
    (hg : ∀ (w : W) y, g (w • y) = algebraMap W A w • g y) (a : A) (y : L) : ev g hg (a ⊗ₜ y) = a • g y := rfl
theorem ev_smul {L T : Type 1} [AddCommGroup L] [Module W L] [AddCommGroup T] [Module A T] (g : L →+ T)
    (hg : ∀ (w : W) y, g (w • y) = algebraMap W A w • g y) (a : A) (z : A ⊗[W] L) : ev g hg (a • z) = a • ev g hg z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b y => rw [TensorProduct.smul_tmul', ev_tmul, ev_tmul, smul_eq_mul, mul_smul]
  | add z z' h h' => rw [smul_add, map_add, map_add, h, h', smul_add]
theorem add_ext {L : Type 1} [AddCommGroup L] [Module W L] {T : Type 1} [AddCommGroup T] {f f' : A ⊗[W] L →+ T}
    (h : ∀ a y, f (a ⊗ₜ y) = f' (a ⊗ₜ y)) (z : A ⊗[W] L) : f z = f' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b y => exact h b y
  | add z z' h h' => rw [map_add, map_add, h, h']
section Pack
variable {S S' : Sys.{1} W} {T T' H H' : Sys.{1} A}
def E (g : Sys.Hom S T (algebraMap W A)) (n : ℕ) : A ⊗[W] S.lim →+ T.M n :=
  ev (A := A) (AddMonoidHom.mk' (fun y : S.lim => g.f n (y.1 n)) fun _ _ => map_add (g.f n) _ _)
    fun w y => LinearMap.map_smulₛₗ (g.f n) w _
theorem E_smul (g : Sys.Hom S T (algebraMap W A)) (n : ℕ) (a : A) (w : A ⊗[W] S.lim) : E g n (a • w) = a • E g n w := ev_smul _ _ a w
theorem E_r (g : Sys.Hom S T (algebraMap W A)) (n : ℕ) (w : A ⊗[W] S.lim) : T.r n (E g (n + 1) w) = E g n w :=
  add_ext (f := (T.r n).toAddMonoidHom.comp (E g (n + 1))) (fun a y => by
    change T.r n (a • g.f (n + 1) (y.1 (n + 1))) = a • g.f n (y.1 n)
    rw [map_smul, g.comm, y.2 n]) w
def nuL {ψ : A →+* A} (ν : Sys.Hom H T ψ) (n : ℕ) : H.lim →+ T.M n :=
  AddMonoidHom.mk' (fun x : H.lim => ν.f n (x.1 n)) fun _ _ => map_add (ν.f n) _ _
def beta (g : Sys.Hom S T (algebraMap W A)) (μ : Sys.Hom T H (RingHom.id A)) : A ⊗[W] S.lim →ₗ[A] H.lim where
  toFun w := ⟨fun n => μ.f n (E g n w), fun n => by rw [μ.comm, E_r]⟩
  map_add' w w' := Subtype.ext (funext fun n => by
    change μ.f n (E g n (w + w')) = μ.f n (E g n w) + μ.f n (E g n w')
    rw [map_add, map_add])
  map_smul' a w := Subtype.ext (funext fun n => by
    change μ.f n (E g n (a • w)) = a • μ.f n (E g n w)
    rw [E_smul, map_smul])
structure Pin (l : ℕ) (g : Sys.Hom S T (algebraMap W A)) {ψ : A →+* A} (ν : Sys.Hom H T ψ) (e : ℕ) (α : H.lim →+ A ⊗[W] S.lim) : Prop where
  sep : ∀ w, (∀ n, E g n w = 0) → w = 0
  pin : ∀ n x, E g n (α x) = (l ^ e) • nuL ν n x
variable {l e e' : ℕ} {g : Sys.Hom S T (algebraMap W A)} {g' : Sys.Hom S' T' (algebraMap W A)} {ψ : A →+* A} {ν : Sys.Hom H T ψ}
  {ν' : Sys.Hom H' T' ψ} {α : H.lim →+ A ⊗[W] S.lim} {α' : H'.lim →+ A ⊗[W] S'.lim}
def tmap {L L' : Type 1} [AddCommGroup L] [Module W L] [AddCommGroup L'] [Module W L'] (τ : A →+* A) {τW : W →+* W} (o : L →ₛₗ[τW] L')
    (hτ : ∀ w, τ (algebraMap W A w) = algebraMap W A (τW w)) : A ⊗[W] L →+ A ⊗[W] L' :=
  TensorProduct.liftAddHom (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun y => τ a ⊗ₜ[W] o y) fun y y' => by rw [map_add, tmul_add])
    fun a a' => AddMonoidHom.ext fun y => by
      change τ (a + a') ⊗ₜ[W] o y = τ a ⊗ₜ[W] o y + τ a' ⊗ₜ[W] o y
      rw [map_add, add_tmul]) fun w a y => by
      change τ (w • a) ⊗ₜ[W] o y = τ a ⊗ₜ[W] o (w • y)
      rw [LinearMap.map_smulₛₗ, Algebra.smul_def, map_mul, hτ, ← Algebra.smul_def, smul_tmul]
end Pack
end CrystallineSemistableComparison.Pb.Fa


