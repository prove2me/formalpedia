-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:12:40.47713+00:00
-- url     : https://prove2.me/submissions/cab10263-de81-4768-af0b-11197efbf6f8

module
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
public import Theorems.hex_82.hex_3b.Thm_DirichletTransform_analyticOnNhd_carlsonRUnitIntervalIntegral_slit
public import Theorems.hex_30.hex_b7.Thm_DirichletTransform_carlsonRVariableDomain_subset_slitDomain


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (a a' : ℂ) (b : ι → ℂ) (ha : 0 < a.re) (ha' : 0 < a'.re) :
    AnalyticOnNhd ℂ (carlsonRUnitIntervalIntegral a a' b)
      carlsonRVariableDomain :=
  (analyticOnNhd_carlsonRUnitIntervalIntegral_slit a a' b ha ha').mono
    carlsonRVariableDomain_subset_slitDomain
end DirichletTransform
