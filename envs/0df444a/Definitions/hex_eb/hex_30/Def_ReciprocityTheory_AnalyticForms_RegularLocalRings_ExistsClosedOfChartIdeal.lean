-- Prove2me | Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
-- name    : ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:28:49.045083+00:00
-- url     : https://prove2.me/theorems/eb30ba29-4d9a-5c56-80f5-32c7ea75919f
-- title:
--   Exists Closed Of Chart Ideal
-- statement:
--   Definitions and structural lemmas for Exists Closed Of Chart Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Theorems.hex_cc.hex_e1.Thm_ReciprocityTheory_AnForm_R_chartOpen_cover
import Theorems.hex_ca.hex_5d.Thm_ReciprocityTheory_AnForm_R_comps_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
section Aff
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)}
theorem AffPres.isNoetherianRing (P : AffPres s) : IsNoetherianRing Γ(W, P.V) := by
  let e : Γ(W, P.V) ≅ CommRingCat.of (MvPolynomial (Fin P.n) ℂ ⧸ P.K) :=
    P.V.topIso.symm ≪≫ (Scheme.Γ.mapIso P.iso.op).symm ≪≫ Scheme.ΓSpecIso _
  exact isNoetherianRing_of_ringEquiv _ e.symm.commRingCatIsoToRingEquiv
end Aff
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace WData
variable (w : WData P D hP)
instance instLft : LocallyOfFiniteType (w.π ≫ toSpecC hP) := w.lft
instance instIsNoetherianW : IsNoetherian w.W := by
  have htop : (⨆ c : w.Idx, (w.pres c.1 c.2).affOpen : w.W.Opens) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨p, hp⟩ := chartOpen_cover hP (w.π.base x)
    have hx : x ∈ w.π ⁻¹ᵁ (chartOpen hP p).1 := hp
    rw [← w.iSup_pres p] at hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨p, i⟩, hi⟩
  exact (isNoetherian_iff_of_finite_iSup_eq_top htop).2 fun c => (w.pres c.1 c.2).isNoetherianRing
def Zb : w.W.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨w.π.base ⁻¹' (projB P D hP : Set (projX P hP)),
      IsClosed.preimage w.π.base.hom.continuous (projB P D hP).2⟩
def bd (c : w.Idx) : Ideal (MvPolynomial (Fin (w.pres c.1 c.2).n) ℂ) :=
  (w.pres c.1 c.2).bdIdeal w.Zb
instance finite_comps : Finite (comps (w.Zb.support : Set w.W)) :=
  (comps_finite _).to_subtype
def rc : ℕ := Nat.card (comps (w.Zb.support : Set w.W))
def compEquiv : Fin w.rc ≃ comps (w.Zb.support : Set w.W) :=
  (Finite.equivFin _).symm
def comp (k : Fin w.rc) : Set w.M := {x | x.1 ∈ ((w.compEquiv k : Set w.W))}
end WData
end
end ReciprocityTheory.AnForm.R


