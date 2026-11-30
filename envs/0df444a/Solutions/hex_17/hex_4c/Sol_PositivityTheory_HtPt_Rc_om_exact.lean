-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.om_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:51:32.083497+00:00
-- url     : https://prove2.me/submissions/e4f61094-c443-42fa-b713-8cf36f8e4315

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Theorems.hex_0e.hex_84.Thm_PositivityTheory_HtPt_Rc_exists_subEquiv
import Theorems.hex_d9.hex_f3.Thm_PositivityTheory_HtPt_Rc_exists_quoEquiv
import Theorems.hex_22.hex_d2.Thm_PositivityTheory_HtPt_Rc_aug_pull
import Theorems.hex_f2.hex_5f.Thm_PositivityTheory_HtPt_Rc_sq_pull
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_1a.hex_66.Thm_ReciprocityTheory_PGsh_Up_sq_eq_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {X N Q : Type} [AddCommGroup X] [AddCommGroup N] [AddCommGroup Q]
variable {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution [IsAlgClosed C] [CharZero C] (hv : v.Integers R) [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) (ι : X →+ N)
    (ψ : N →+ Q) (hψ : Function.Surjective ψ) (hι : Function.Injective ι) (hex : ι.range = ψ.ker)
    (g : N → C) (hg : g ∈ augIdeal AA.carrier)
    (hr : LinearMap.funLeft R C ι g ∈
      sqIdeal (augIdeal (AA.carrier.map (LinearMap.funLeft R C ι)))) :
    ∃ b ∈ augIdeal (AA.carrier.comap (LinearMap.funLeft R C ψ)),
      g - LinearMap.funLeft R C ψ b ∈ sqIdeal (augIdeal AA.carrier) := by
  classical
  obtain ⟨e, he⟩ := exists_subEquiv ι hι _ rfl
  obtain ⟨e', he'⟩ := exists_quoEquiv ψ hψ ι.range hex
  have : Fintype (N ⧸ ι.range) := Fintype.ofFinite _
  obtain ⟨-, -, -, h3iv⟩ := ReciprocityTheory.PGsh.L2.h3 C R inferInstance inferInstance v hv N ι.range AA
  have hres : ∀ f : N → C, LinearMap.funLeft R C (e.symm : ι.range →+ X)
      (LinearMap.funLeft R C ι f) = resK (R := R) ι.range f := by
    intro f
    funext k
    show f (ι (e.symm k)) = f k
    rw [← he, AddEquiv.apply_symm_apply]
  have h1 := sq_pull (e.symm : ι.range →+ X) _ (AA.carrier.map (resK (R := R) ι.range))
    (by rintro _ ⟨f, hf, rfl⟩; rw [hres]; exact ⟨f, hf, rfl⟩) hr
  rw [hres, sq_eq_mul] at h1
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (h3iv g hg h1)
  obtain ⟨b, hb, rfl⟩ := hu
  have hp : ∀ b : N ⧸ ι.range → C, LinearMap.funLeft R C ψ
      (LinearMap.funLeft R C (e' : Q →+ N ⧸ ι.range) b) = pullQ (R := R) ι.range b := by
    intro b
    funext x
    show b (e' (ψ x)) = b x
    rw [he']
  refine ⟨LinearMap.funLeft R C (e' : Q →+ N ⧸ ι.range) b, aug_pull _ _ _ ?_ hb, ?_⟩
  · intro f hf
    show LinearMap.funLeft R C ψ _ ∈ AA.carrier
    rw [hp]
    exact hf
  · rw [hp, ← huw, add_sub_cancel_left, sq_eq_mul]
    exact hw
end PositivityTheory.HtPt.Rc
