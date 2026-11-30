-- Prove2me | Definitions.hex_53.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TwoNeZeroNat
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TwoNeZeroNat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:46.741027+00:00
-- url     : https://prove2.me/theorems/53c362d4-ed1f-5f40-9d6f-633d0b869766
-- title:
--   Two Ne Zero Nat
-- statement:
--   Definitions and structural lemmas for Two Ne Zero Nat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TwoNeZeroNat.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.hecke_existence.HasChar :
    ℕ → {M : ℕ} → DirichletCharacter ℂ M → (UpperHalfPlane → ℂ) → Prop :=
    fun (k : ℕ) {M : ℕ} (χ : DirichletCharacter ℂ M) (f : UpperHalfPlane → ℂ) ↦
      ∀ γ ∈ CongruenceSubgroup.Gamma0 M,
        SlashAction.map (↑k : ℤ) γ f =
          (χ : ZMod M → ℂ) (↑((↑γ : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℤ) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) : ZMod M) • f
noncomputable def UpperTheory.Reformulated.B.hecke_existence.coef :
    (UpperHalfPlane → ℂ) → ℕ → ℂ :=
    fun (f : UpperHalfPlane → ℂ) (n : ℕ) ↦ (PowerSeries.coeff n : PowerSeries ℂ → ℂ) (UpperHalfPlane.qExpansion (1 : ℝ) f)
noncomputable def UpperTheory.Reformulated.B.hecke_existence.HeckeEx :
    Prop :=
    ∀ (N k : ℕ) [NeZero N],
      (1 : ℕ) ≤ k →
        ∀ (χ : DirichletCharacter ℂ N)
          (f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma1 N)) (↑k : ℤ)),
          UpperTheory.Reformulated.B.hecke_existence.HasChar k χ (⇑f : UpperHalfPlane → ℂ) →
            ∀ (p : ℕ),
              Nat.Prime p →
                ∃ (g : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma1 N)) (↑k : ℤ)),
                  UpperTheory.Reformulated.B.hecke_existence.HasChar k χ (⇑g : UpperHalfPlane → ℂ) ∧
                    ∀ (n : ℕ),
                      (1 : ℕ) ≤ n →
                        UpperTheory.Reformulated.B.hecke_existence.coef (⇑g : UpperHalfPlane → ℂ) n =
                          UpperTheory.Reformulated.B.hecke_existence.coef (⇑f : UpperHalfPlane → ℂ) (p * n) +
                            (χ : ZMod N → ℂ) (↑p : ZMod N) * (↑p : ℂ) ^ (k - (1 : ℕ)) *
                              if p ∣ n then UpperTheory.Reformulated.B.hecke_existence.coef (⇑f : UpperHalfPlane → ℂ) (n / p) else (0 : ℂ)
namespace UpperTheory.Reformulated.B.hecke_existence
open UpperHalfPlane Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups ModularForm
noncomputable def matU (p : ℕ) [NeZero p] (j : ℤ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)]
    (by simp [det_fin_two, NeZero.ne p])
noncomputable def matV (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [det_fin_two, NeZero.ne p])
noncomputable def term {N : ℕ} (k p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ N)
    (f : ℍ → ℂ) (x : OnePoint (ZMod p)) : ℍ → ℂ :=
  x.elim (χ p • f ∣[(k : ℤ)] (matV p)) (fun i ↦ f ∣[(k : ℤ)] (matU p (-(i.val : ℤ))))
def Kills {p : ℕ} (a b c d : ZMod p) (x : OnePoint (ZMod p)) : Prop :=
  x.elim (a = 0 ∧ c = 0) (fun i ↦ a * i + b = 0 ∧ c * i + d = 0)
end UpperTheory.Reformulated.B.hecke_existence


