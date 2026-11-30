-- Prove2me | Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
-- name    : SYK_CLT_Chaos_PartitionSymmetry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:08:43.290142+00:00
-- url     : https://prove2.me/theorems/7b6f17d4-d6ff-5baf-8f94-545db16b34cd
-- title:
--   Partition Symmetry
-- statement:
--   Definitions and structural lemmas for Partition Symmetry, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments

set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
theorem Setting.ZGaussian_memLp {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    MemLp (fun g : InteractionIndex (S.N n) q → ℝ =>
      S.Z β n (WithLp.toLp 2 g)) 2
      (gaussianCouplings (InteractionIndex (S.N n) q)) := by
  let ι := InteractionIndex (S.N n) q
  have h := (S.partition_moments β n).1
  change MemLp (S.Z β n) 2
    ((gaussianCouplings ι).map (MeasurableEquiv.toLp 2 (ι → ℝ))) at h
  exact ((MeasurableEquiv.toLp 2 (ι → ℝ)).memLp_map_measure_iff).mp h
@[expose] noncomputable def Setting.ZGaussianLp {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    Lp ℝ 2 (gaussianCouplings (InteractionIndex (S.N n) q)) :=
  (S.ZGaussian_memLp β n).toLp
    (fun g => S.Z β n (WithLp.toLp 2 g))
@[expose] noncomputable def Setting.YGaussianLp {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    Lp ℝ 2 (gaussianCouplings (InteractionIndex (S.N n) q)) :=
  (S.meanZ β n)⁻¹ • S.ZGaussianLp β n
end SYK.CLT


