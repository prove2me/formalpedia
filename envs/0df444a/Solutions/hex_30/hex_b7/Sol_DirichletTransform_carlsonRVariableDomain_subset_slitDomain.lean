-- Prove2me | solution 1 for DirichletTransform.carlsonRVariableDomain_subset_slitDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:00.661344+00:00
-- url     : https://prove2.me/submissions/d68a556f-4112-4023-ba28-7217019884d7

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane


set_option autoImplicit true
@[expose] public section
open Complex
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace DirichletTransform
theorem _root_.solution :
    (carlsonRVariableDomain : Set (ι → ℂ)) ⊆ carlsonRSlitDomain :=
  fun _ hz i => carlsonRightHalfPlane_subset_slitPlane (hz i)
end DirichletTransform
