-- Prove2me | solution 1 for ChainMapGadgets.eq_92
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:34:10.36164+00:00
-- url     : https://prove2.me/submissions/e88db1fb-8d0e-4cac-9d9a-c5913b9a385c

import Mathlib
import Definitions.hex_96.hex_de.Def_ChainMapGadgets_LogicalAction

set_option autoImplicit false

open Matrix

open ChainMapGadgets

namespace P2M_2f3386b0

lemma gammaAB_add {nA nB kA kB : ℕ} (LXA : Matrix (Fin kA) (Fin nA) (ZMod 2))
    (LXB : Matrix (Fin kB) (Fin nB) (ZMod 2)) (ζ ζ' : Matrix (Fin nA) (Fin nB) (ZMod 2)) :
    GammaAB LXA LXB (ζ + ζ') = GammaAB LXA LXB ζ + GammaAB LXA LXB ζ' := by
  unfold GammaAB
  rw [Matrix.mul_add, Matrix.add_mul]

lemma gammaAB_smul {nA nB kA kB : ℕ} (LXA : Matrix (Fin kA) (Fin nA) (ZMod 2))
    (LXB : Matrix (Fin kB) (Fin nB) (ZMod 2)) (c : ZMod 2)
    (ζ : Matrix (Fin nA) (Fin nB) (ZMod 2)) :
    GammaAB LXA LXB (c • ζ) = c • GammaAB LXA LXB ζ := by
  unfold GammaAB
  rw [Matrix.mul_smul, Matrix.smul_mul]

end P2M_2f3386b0

theorem solution (A B : CSSCode) {kA kB : ℕ}
    (LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLXA : IsXLogicalBasis A LXA) (hLXB : IsXLogicalBasis B LXB) :
    (∀ ζ ∈ Diag1 B A, ∀ ζ' ∈ Diag1 B A,
        GammaAB LXA LXB (ζ + ζ') = GammaAB LXA LXB ζ + GammaAB LXA LXB ζ') ∧
      (∀ (c : ZMod 2), ∀ ζ ∈ Diag1 B A, GammaAB LXA LXB (c • ζ) = c • GammaAB LXA LXB ζ) ∧
      ∀ {t : ℕ} (TCZ : Matrix (Fin kA) (Fin kB) (ZMod 2) →ₗ[ZMod 2] (Fin t → ZMod 2))
        (b : Fin t → ZMod 2),
        targetedDiagFamily B A LXA LXB TCZ b = ∅ ∨
          ∀ ζ0 ∈ targetedDiagFamily B A LXA LXB TCZ b,
            targetedDiagFamily B A LXA LXB TCZ b =
              (fun δ => ζ0 + δ) '' {δ | δ ∈ Diag1 B A ∧ TCZ (GammaAB LXA LXB δ) = 0} := by
  refine ⟨fun ζ _ ζ' _ => P2M_2f3386b0.gammaAB_add LXA LXB ζ ζ',
    fun c ζ _ => P2M_2f3386b0.gammaAB_smul LXA LXB c ζ, ?_⟩
  intro t TCZ b
  right
  rintro ζ0 ⟨hζ0, hb⟩
  ext ζ
  constructor
  · rintro ⟨hζ, hζb⟩
    refine ⟨ζ - ζ0, ⟨Submodule.sub_mem _ hζ hζ0, ?_⟩, ?_⟩
    · have h1 : GammaAB LXA LXB ζ = GammaAB LXA LXB ζ0 + GammaAB LXA LXB (ζ - ζ0) := by
        rw [← P2M_2f3386b0.gammaAB_add, add_sub_cancel]
      rw [h1, map_add, hb] at hζb
      have h2 : TCZ (GammaAB LXA LXB (ζ - ζ0)) = b - b := by
        rw [eq_sub_iff_add_eq, add_comm, hζb]
      rw [h2, sub_self]
    · simp only
      abel
  · rintro ⟨δ, ⟨hδ, hδ0⟩, rfl⟩
    refine ⟨Submodule.add_mem _ hζ0 hδ, ?_⟩
    rw [P2M_2f3386b0.gammaAB_add, map_add, hb, hδ0, add_zero]
