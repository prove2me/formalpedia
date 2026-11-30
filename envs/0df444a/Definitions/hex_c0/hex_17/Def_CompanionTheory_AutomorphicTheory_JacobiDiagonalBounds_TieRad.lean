-- Prove2me | Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
-- name    : CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:17:15.833419+00:00
-- url     : https://prove2.me/theorems/c0173917-2633-43ad-aa04-57dfdd4cab48
-- title:
--   Tie Rad
-- statement:
--   Definitions and structural lemmas for Tie Rad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_3b.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_add
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_9b.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_zero
import Theorems.hex_40.hex_2d.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_actA_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
section act
variable (P : M.Par)
theorem act_diag (d : M.Ty P → (MA.DQ P).Pr) (f : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (Matrix.diagonal d) f = fun ρ => (d ρ).1 (f ρ) := by
  funext ρ
  show ∑ π', (Matrix.diagonal d ρ π').1 (f π') = (d ρ).1 (f ρ)
  rw [Finset.sum_eq_single ρ (fun b _ hb => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hb)]; rfl)
    (fun h => absurd (Finset.mem_univ ρ) h), Matrix.diagonal_apply_eq]
theorem act_smul (c : ℂ) (a : MA.A P (MA.DQ P)) (f : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (c • a) f = c • MA.actA P a f := by
  rw [Algebra.smul_def, Gauge.actA_mul, Matrix.algebraMap_eq_diagonal, act_diag]
  rfl
def opA (l : Fin P.r) : Fin 6 → MA.A P (MA.DQ P) :=
  ![MA.pA P (MA.DQ P) l, MA.cA P (MA.DQ P) l, MA.ciA P (MA.DQ P) l, MA.pbA P (MA.DQ P) l, MA.cbA P (MA.DQ P) l,
    MA.cbiA P (MA.DQ P) l]
def fnA : Fin 6 → MA.A P (MA.DQ P) :=
  ![MA.zA P (MA.DQ P), MA.ziA P (MA.DQ P), MA.zbA P (MA.DQ P), MA.zbiA P (MA.DQ P), MA.ggA P (MA.DQ P),
    MA.ggiA P (MA.DQ P)]
def gM (l : ℕ) (L : R.LevelData (MA.A P (MA.DQ P)) P.r) {S : Type} [Fintype S] [DecidableEq S]
    (w : List (Wd.Letter ℂ S)) (e : Wd.Ix S) : MA.A P (MA.DQ P) :=
  ∑ e', (Fr.ofWord L (MA.startM P (MA.DQ P) l) w).F e e' * Wd.uw (MA.sites P (MA.DQ P)) w e'
end act
section tied
variable {P : M.Par} {V : Type} [AddCommGroup V] [Module ℂ V] (τ : V →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT))
def IsIntertwinedEndomorphism (X : Module.End ℂ V) (am : MA.A P (MA.DQ P)) : Prop := ∀ Φ, τ (X Φ) = MA.actA P am (τ Φ)
def intertwiningRelation : SRel (Q.Pr V) (MA.A P (MA.DQ P)) where
  r a am := IsIntertwinedEndomorphism τ a.1 am ∧ IsIntertwinedEndomorphism τ (star a).1 (star am)
  zero := by
    refine ⟨fun Φ => ?_, fun Φ => ?_⟩
    · rw [Gauge.actA_zero]; exact map_zero τ
    · rw [star_zero, star_zero, Gauge.actA_zero]; exact map_zero τ
  one := by
    refine ⟨fun Φ => ?_, fun Φ => ?_⟩
    · rw [jdh_actA_one]; rfl
    · rw [star_one, star_one, jdh_actA_one]; rfl
  add {a a' b b'} h h' := by
    refine ⟨fun Φ => ?_, fun Φ => ?_⟩
    · rw [Gauge.actA_add, ← h.1, ← h'.1, ← map_add]; rfl
    · rw [star_add, star_add, Gauge.actA_add, ← h.2, ← h'.2, ← map_add]; rfl
  mul {a a' b b'} h h' := by
    refine ⟨fun Φ => ?_, fun Φ => ?_⟩
    · rw [Gauge.actA_mul, ← h'.1, ← h.1]; rfl
    · rw [star_mul, star_mul, Gauge.actA_mul, ← h.2, ← h'.2]; rfl
  smul c a a' h := by
    refine ⟨fun Φ => ?_, fun Φ => ?_⟩
    · rw [act_smul, ← h.1, ← map_smul]; rfl
    · rw [star_smul, star_smul, act_smul, ← h.2, ← map_smul]; rfl
  star {a a'} h := ⟨h.2, by rw [star_star, star_star]; exact h.1⟩
variable {τ}
end tied
section radial
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
  {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)}
structure BaseTie (X : Q.ActualOps P.k P.r z z' π π')
    (τ : Q.RadSp P.k P.r z z' π π' →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT)) : Prop where
  op : ∀ l j, IsIntertwinedEndomorphism τ (X.op l j) (opA P l j)
  fn : ∀ j, IsIntertwinedEndomorphism τ (X.fn j) (fnA P j)
  t : ∀ (Y : ℝ) a b, IsIntertwinedEndomorphism τ (X.t (Y : ℂ) a b) (MA.QQr P (MA.DQ P) (Y : ℂ) a b)
end radial
end
end Formalism.FourierDecayAlt.P.NormalFormRelations


