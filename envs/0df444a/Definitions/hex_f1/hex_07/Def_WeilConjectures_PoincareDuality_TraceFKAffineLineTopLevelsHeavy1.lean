-- Prove2me | Definitions.hex_f1.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy1
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T09:57:29.506198+00:00
-- url     : https://prove2.me/theorems/f1076afb-d12d-5d68-a159-7d02f9beac86
-- title:
--   The Kummer levels of the projective line
-- statement:
--   `projectiveLineKummerLevels`: the system $R^2\pi_*\Lambda_\nu\cong\Lambda_\nu$ on $\mathbb P^1_A$, compatible in $\nu$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_45.hex_c0.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigher
import Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Theorems.hex_b5.hex_e4.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_projectiveLineKummerMap
import Definitions.hex_20.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevelsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer levels of the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Assembly (iotaLam)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 400000 in

/-- The compatible system `R²π_* Λ_ν ≅ Λ_ν` for the projective line. -/
def projectiveLineKummerLevels (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] :
    CurveTr.Dsh ℓ (Spec (.of A)) ≅ CurveTr.Dsh ℓ (P1 A) ⋙ higherDirectImage (P1.π A) 2 := by
  let ρ := algebraMap K A
  let n (ν : ℕ) := ℓ ^ (ν + 1)
  let ζ := (WeilConjectures.Etale.exists_compatible_roots K hℓ).choose
  have hζ := (WeilConjectures.Etale.exists_compatible_roots K hℓ).choose_spec.1
  have hstep := (WeilConjectures.Etale.exists_compatible_roots K hℓ).choose_spec.2
  have hp (ν : ℕ) : (ρ (ζ ν)) ^ n ν = 1 := by
    rw [← map_pow, (hζ ν).pow_eq_one, map_one]
  have hu (ν k : ℕ) (hk : 0 < k) (hk' : k < n ν) : IsUnit ((ρ (ζ ν)) ^ k - 1) := by
    have hne : ζ ν ^ k - 1 ≠ 0 :=
      sub_ne_zero.2 (fun h ↦ (Nat.not_dvd_of_pos_of_lt hk hk') ((hζ ν).dvd_of_pow_eq_one k h))
    simpa only [map_sub, map_pow, map_one] using (isUnit_iff_ne_zero.2 hne).map ρ
  have hN (ν : ℕ) : (n ν : K) ≠ 0 := natCast_pow_ne_zero ℓ hℓ _
  have hA (ν : ℕ) : IsUnit (n ν : A) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.2 (hN ν)).map ρ
  have hΓ (ν : ℕ) : IsUnit (n ν : Γ(P1 A, ⊤)) :=
    isUnit_natCast (P1.π A ≫ Spec.map (CommRingCat.ofHom ρ)) (n ν) (hN ν)
  let T : CurveTr.Dsh ℓ (Spec (.of A)) ⟶
      CurveTr.Dsh ℓ (P1 A) ⋙ higherDirectImage (P1.π A) 2 :=
    NatTrans.ofSequence
      (fun ν ↦ projectiveLineKummerMap A (n ν) (hp ν) (hu ν) (hΓ ν)) (fun ν ↦ by
        have hL : (CurveTr.Lseq ℓ).map (homOfLE (ν.le_add_right 1)) = iotaLam.{0} ℓ ν :=
          Functor.ofSequence_map_homOfLE_succ _ ν
        have he : (ρ (ζ (ν + 1))) ^ ℓ = ρ (ζ ν) := by rw [← map_pow, hstep ν]
        change (constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1}).map
            ((CurveTr.Lseq ℓ).map (homOfLE (ν.le_add_right 1))) ≫
              projectiveLineKummerMap A (n (ν + 1)) (hp (ν + 1)) (hu (ν + 1)) (hΓ (ν + 1)) =
          projectiveLineKummerMap A (n ν) (hp ν) (hu ν) (hΓ ν) ≫
            (higherDirectImage (P1.π A) 2).map
              ((constantSheaf (smallEtaleSiteTopology (P1 A)) Ab.{1}).map
                ((CurveTr.Lseq ℓ).map (homOfLE (ν.le_add_right 1))))
        rw [hL]
        exact (projectiveLineKummerMap_iotaLam ℓ ν A (hp ν) (hp (ν + 1)) (hu ν)
          (hu (ν + 1)) he (hΓ ν) (hΓ (ν + 1))).symm)
  have : ∀ ν, IsIso (T.app ν) := fun ν ↦
    WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLineKummerMap K (n ν) (hp ν) (hu ν) (hΓ ν) (hA ν)
  letI : IsIso T := NatIso.isIso_of_isIso_app T
  exact asIso T

end WeilConjectures.PoincareDuality.TraceFK


