-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_generic_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:37:42.741518+00:00
-- url     : https://prove2.me/submissions/01e467b9-480f-4132-a1fe-37463cd4c0fd

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_b1.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_smul
import Theorems.hex_6c.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_mem
import Theorems.hex_00.hex_b3.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_unique
import Theorems.hex_54.hex_ae.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_comp_osmul
import Theorems.hex_c7.hex_8b.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_compUU
import Theorems.hex_08.hex_e7.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_compMplus
import Theorems.hex_08.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_mem_lp
import Theorems.hex_ec.hex_d7.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_le_lp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hI : HInd F F')
    (hU : HU Λ F F') {g : ℕ} (hg : g ≠ 0) (hgen : IsGeneric Λ g F F')
    (P : HeightOneSpectrum (𝓞 E)) {l₀ : S.V} (hl : l₀ ∈ Λ) {a a' : E}
    (hc : d_Comp F F' ((g : E) • l₀) a a') :
    d_PInt P a ∧ d_PInt P a' ∧ d_PInt P ((a + a') / g) := by
  have hgE : (g : E) ≠ 0 := Nat.cast_ne_zero.2 hg
  obtain ⟨ξ, hξ, hloc⟩ := hgen
  have hlU : l₀ ∈ UUE Λ F F' := by
    rw [hU]
    have := Submodule.smul_mem _ ((g : E)⁻¹) (d_comp_mem hc)
    rwa [smul_smul, inv_mul_cancel₀ hgE, one_smul] at this
  have hlB : l₀ ∈ d_lp P (BLat Λ F F') := d_le_lp P _ ⟨hl, hlU⟩
  by_cases hgP : (g : 𝓞 E) ∈ P.asIdeal
  · have e := (hloc P).1 hgP
    have hlM : l₀ ∈ d_lp P (Mplus Λ g F F' ξ) := by
      have h := hlB
      change l₀ ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal _ at h
      rw [e] at h
      exact h
    obtain ⟨s, hs, hsm⟩ := d_mem_lp.1 hlM
    obtain ⟨c, t, h⟩ := d_compMplus hz hg hξ hsm
    have h2 := d_comp_osmul s hc
    rw [smul_comm] at h2
    obtain ⟨e1, e2⟩ := d_comp_unique hI h2 h
    refine ⟨⟨s, hs, (g : 𝓞 E) * c - t, by rw [e1]; push_cast; ring⟩, ⟨s, hs, t, e2⟩,
      ⟨s, hs, c, ?_⟩⟩
    field_simp
    linear_combination e1 + e2
  · have e := (hloc P).2 hgP
    have hlM : l₀ ∈ d_lp P (UU Λ F F') := by
      have h := hlB
      change l₀ ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal _ at h
      rw [e] at h
      exact h
    obtain ⟨s, hs, hsm⟩ := d_mem_lp.1 hlM
    obtain ⟨c, t, h⟩ := d_compUU hz hz' hsm
    have h3 := d_comp_smul (g : E) h
    have h2 := d_comp_osmul s hc
    rw [smul_comm] at h2
    obtain ⟨e1, e2⟩ := d_comp_unique hI h2 h3
    refine ⟨⟨s, hs, (g : 𝓞 E) * c, by rw [e1]; push_cast; ring⟩,
      ⟨s, hs, (g : 𝓞 E) * t, by rw [e2]; push_cast; ring⟩, ⟨s, hs, c + t, ?_⟩⟩
    field_simp
    push_cast
    linear_combination e1 + e2
end Formalism.MainNotions.LatticeGluingRadicals
