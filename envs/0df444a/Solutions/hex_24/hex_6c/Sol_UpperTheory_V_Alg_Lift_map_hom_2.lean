-- Prove2me | solution 2 for UpperTheory.V.Alg.Lift.map_hom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:45.39842+00:00
-- url     : https://prove2.me/submissions/4cb417b1-7fcd-49d0-ab12-75b05a1cec56

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries
open UpperTheory UpperTheory.V UpperTheory.V.Alg
attribute [instance] IsCO.complete IsCO.isLocalHom
attribute [instance] WPres.fin
variable (O : Type) [CommRing O] [IsLocalRing O] {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [Fintype ι]
  [DecidableEq ι] (rbar : Γ →* Matrix ι ι (ResidueField O))
variable {O rbar} {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing R'] [Algebra O R'] [IsCO O R']
theorem solution (f : R →ₐ[O] R') (r : Lift O rbar R) (g : Γ) (a b : ι) :
    (r.map f).hom g a b = f (r.hom g a b) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold r.map; try unfold r.hom; first | rfl | ring | abel | norm_num | simp_all | grind)
