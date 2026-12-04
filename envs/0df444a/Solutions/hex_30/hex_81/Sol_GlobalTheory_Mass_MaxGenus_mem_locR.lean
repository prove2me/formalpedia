-- Prove2me | solution 1 for GlobalTheory.Mass.MaxGenus.mem_locR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:22:02.882618+00:00
-- url     : https://prove2.me/submissions/45165e4d-50eb-4458-aa3c-91beb84443d6

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_b1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemHcompl
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodulaStatement
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMaximalIntegralHermitianLatticeOrthonormalStatement
import Definitions.hex_e7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminanStatement
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlaceStatement
import Definitions.hex_8f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeBadPrimesIffGramDetStatement
import Definitions.hex_9c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemGenusIffMaximalIntegralHermitianLattice
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_Mass_MaxGenus_mem_loc
import Theorems.hex_d9.hex_3f.Thm_GlobalTheory_Mass_MaxGenus_val_one
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.MaxGenus
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.MaxGenus
theorem _root_.solution {p : HeightOneSpectrum (𝓞 K)} (hc : conjIdeal (K := K) p.asIdeal = p.asIdeal)
    (a : K) : a ∈ locR (K := K) p.asIdeal ↔ p.valuation K a ≤ 1 := by
  rw [locR, mem_loc hc]
  constructor
  · rintro ⟨s, hs, hr⟩
    obtain ⟨r, e⟩ := Submodule.mem_one.1 hr
    have : p.valuation K (algebraMap (𝓞 K) K r) ≤ 1 := p.valuation_le_one r
    rwa [e, Algebra.smul_def, map_mul, val_one hs, one_mul] at this
  · intro ha
    obtain ⟨n, d, e⟩ := p.exists_primeCompl_mul_eq_of_integer a ha
    exact ⟨d, d.2, Submodule.mem_one.2 ⟨n, by rw [Algebra.smul_def, mul_comm, e]⟩⟩
end GlobalTheory.Mass.MaxGenus
