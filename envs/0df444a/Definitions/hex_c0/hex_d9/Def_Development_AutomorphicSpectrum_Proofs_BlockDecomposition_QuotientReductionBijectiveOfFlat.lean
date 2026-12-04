-- Prove2me | Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:54:26.206467+00:00
-- url     : https://prove2.me/theorems/c0d9a5bf-34f8-5c8f-b6f8-78a3b52ac99c
-- title:
--   Quotient Reduction Bijective Of Flat
-- statement:
--   Definitions and structural lemmas for Quotient Reduction Bijective Of Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientReductionBijectiveOfFlat.lean

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
namespace GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
def Sh (L : Cx.{1} W) : ℕ → Type 1
  | 0 => PUnit
  | n + 1 => L.X n
instance instAC (L : Cx.{1} W) : ∀ n, AddCommGroup (Sh L n)
  | 0 => (inferInstance : AddCommGroup PUnit)
  | n + 1 => (inferInstance : AddCommGroup (L.X n))
instance instMod (L : Cx.{1} W) : ∀ n, Module W (Sh L n)
  | 0 => (PUnit.module : Module W PUnit.{2})
  | n + 1 => (inferInstance : Module W (L.X n))
def shD (L : Cx.{1} W) : ∀ n, Sh L n →ₗ[W] Sh L (n + 1)
  | 0 => 0
  | n + 1 => L.d n
def sdL (L : Cx.{1} W) (n : ℕ) : Sh L n →ₗ[W] L.X n := shD L n
theorem d_shD (L : Cx.{1} W) (n : ℕ) (y : Sh L n) : L.d n (shD L n y) = 0 := by
  cases n with
  | zero => exact map_zero _
  | succ n => exact L.dd n y
def gf {K L : Cx.{1} W} (f : Cx.Hom K L (RingHom.id W)) (n : ℕ) : K.X n →ₗ[W] Sh L (n + 1) := f.f n
def cone {K L : Cx.{1} W} (f : Cx.Hom K L (RingHom.id W)) : Cx.{1} W where
  X n := K.X n × Sh L n
  d n := LinearMap.prod ((K.d n) ∘ₗ LinearMap.fst W _ _)
    (((gf f n) ∘ₗ LinearMap.fst W _ _) - (shD L n) ∘ₗ LinearMap.snd W _ _)
  dd n x := by
    refine Prod.ext (K.dd n x.1) ?_
    change gf f (n + 1) (K.d n x.1) - shD L (n + 1) (gf f n x.1 - shD L n x.2) = 0
    have e : shD L (n + 1) (gf f n x.1 - shD L n x.2) = gf f (n + 1) (K.d n x.1) := by
      have h1 : shD L (n + 1) (shD L n x.2) = 0 := d_shD L n x.2
      have h2 : shD L (n + 1) (gf f n x.1) = gf f (n + 1) (K.d n x.1) := f.comm n x.1
      rw [map_sub, h1, h2, sub_zero]
    rw [e, sub_self]
section Main
variable {l : ℕ}
end Main
end GlobalTheory.CompanionTheory.QredFlat


