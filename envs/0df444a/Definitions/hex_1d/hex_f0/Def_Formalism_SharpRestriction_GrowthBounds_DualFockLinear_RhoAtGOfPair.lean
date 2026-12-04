-- Prove2me | Definitions.hex_1d.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoAtGOfPair
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoAtGOfPair
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:46:02.474231+00:00
-- url     : https://prove2.me/theorems/1df06db1-ab6a-5b58-859d-545233869e56
-- title:
--   Rho At GOf Pair
-- statement:
--   Definitions and structural lemmas for Rho At GOf Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RhoAtGOfPair.lean

import Definitions.hex_88.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTop
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
section At
variable (p n' : ℕ) {W Qq O Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [Field Kf]
  [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O) {m : ℕ} (r : ℕ) (TT : Finset (Fin n')) (d : Fin n' → ℕ)
  (rest lam : Fin n' → Fin (m + 1) → ℤ)
def PairAt (c0 : ℕ) (bK : ℝ) (e : Edge W Qq (m + 1)) (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d))) : Prop :=
  ∃ (κ0 κf : ℕ) (Ψ0 : Module.Dual Kf (Vsp Kf lam) ≃ₗ[Kf] Vsp Kf lam)
    (Ψf : Module.Dual Kf (Vsp Kf (flW (m := m) d)) ≃ₗ[Kf] Vsp Kf (flW (m := m) d)),
    ((κ0 + κf : ℕ) : ℝ) ≤ bK ∧
    (∀ T ∈ dualLat O Kf (HL (O := O) ι σ (flW d) e.tgt), Ψf T ∈ HL (O := O) ι σ (flW d) (latDual e.tgt)) ∧
    (∀ e' : Edge W Qq (m + 1), IsEdge p n' r e' → e'.tgt = e.tgt → ∀ T ∈ Re' p ι σ w r (flW d) e',
      Ψf T ∈ Re p ι σ w r (flW d) e'.dual) ∧
    (∀ y ∈ Re p ι σ w r (flW d) e.dual, Ψf.symm ((p : Kf) ^ κf • y) ∈ Re' p ι σ w r (flW d) e) ∧
    (∀ y ∈ HL (O := O) ι σ lam (latDual e.tgt), Ψ0.symm ((p : Kf) ^ κ0 • y) ∈ dualLat O Kf (HL (O := O) ι σ lam e.tgt)) ∧
    (∀ e' : Edge W Qq (m + 1), IsEdge p n' r e' → e'.tgt = e.tgt → ∀ y ∈ Re p ι σ w r lam e'.dual,
      Ψ0.symm ((p : Kf) ^ κ0 • y) ∈ Re' p ι σ w r lam e') ∧
    (∀ G ∈ Re' p ι σ w r lam e, Ψ0 G ∈ Re p ι σ w r lam e.dual) ∧
    (Re p ι σ w r lam e.dual ≤ Submodule.span O {z : Vsp Kf lam | ∃ y ∈ Re p ι σ w r (flW d) e.dual,
      ∃ β ∈ Re p ι σ w r rest e.dual, (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = (y : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) * (β : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)}) ∧
    (∀ (β : Vsp Kf rest) (F : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O)) (s : Vsp Kf rest) (u : Vsp Kf lam),
      ((u : Vsp Kf lam) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = ((Θ F : Vsp Kf (flW (m := m) d)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) * ((s : Vsp Kf rest) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) →
      ∃ F' : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O),
        (F' : MvPolynomial (Fin n' × Fin (m + 1)) (KK O)) ∈
          OpCl TT c0 (Submodule.span (KK O) {(F : MvPolynomial (Fin n' × Fin (m + 1)) (KK O))}) ∧
        ∀ (T : Module.Dual Kf (Vsp Kf (flW (m := m) d))) (z : Vsp Kf lam),
          (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = ((Ψf T : Vsp Kf (flW (m := m) d)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) * (β : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) →
          (p : Kf) ^ Ar r rest * ((p : Kf) ^ κ0 * Ψ0.symm z u) = T (Θ F'))
end At
end Formalism.MainNotions.TestSideCounting


