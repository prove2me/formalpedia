-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.fix_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:23:21.640775+00:00
-- url     : https://prove2.me/submissions/4ec68934-cb77-446e-8701-a0482c8096a9

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution {Δ : K} (L : IsLoc O Δ) {S : Set (Etau K τ)} {t t' : K} {y : (Etau K τ)ˣ} (hy : Gen O τ S y)
    (h : IsFixP O τ t S) (h' : IsFixP O τ t' S) (ht : t ≠ 0) : ∃ r : O, t' = algebraMap O K r * t := by
  haveI := L.frac
  obtain ⟨f, rfl⟩ := h.fg
  have star_sm : ∀ (c : K) (w : Etau K τ), star (c • w) = c • star w := by
    intro c w
    ext <;> simp <;> ring
  have hmem : ∀ w ∈ (Submodule.span O (f : Set (Etau K τ))), (t' / t) • w ∈ Submodule.span O (f : Set (Etau K τ)) := by
    intro w hw
    have hw' := (h'.dual w).1 hw
    show (t' / t) • w ∈ ((Submodule.span O (f : Set (Etau K τ)) : Set (Etau K τ)))
    rw [h.dual]
    intro x hx
    have e : t * (x * star ((t' / t) • w)).im = t' * (x * star w).im := by
      rw [star_sm, mul_smul_comm]
      simp
      field_simp
    rw [e]
    exact hw' x hx
  have hne : Submodule.span O (f : Set (Etau K τ)) ≠ ⊥ := by
    intro hb
    have h1 : (1 : Etau K τ) ∈ ((Submodule.span O (f : Set (Etau K τ)) : Set (Etau K τ))) := by
      rw [h.dual]
      intro x hx
      rw [hb] at hx
      simp at hx
      subst hx
      simp
    rw [hb] at h1
    simp at h1
  have hint : IsIntegral O (t' / t) :=
    isIntegral_of_smul_mem_submodule _ hne ⟨f, rfl⟩ _ hmem
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨r, by rw [hr]; field_simp⟩
end UpperTheory.V.Z.Sym.Loc.PS
