-- Prove2me | solution 1 for Formalism.L2.Col.mem_EqFun_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:43:23.079708+00:00
-- url     : https://prove2.me/submissions/a2c303ab-e062-4b2f-8bcc-90a3de4a8abe

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_fe.hex_72.Thm_Formalism_L2_Col_mem_formGSD_EqFun
import Theorems.hex_dc.hex_c6.Thm_Formalism_L2_Col_trF_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n r : ℕ}
variable {SG0 Q : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (C : CoefPk X n (DecoSet X.E n ST SG))
    {ι : GLG X.E r SG0 →* GLG X.E n SG} {ΛP ΛK : LevFam X.E X.K n SG} {Λ0 : LevFam X.E X.K r SG0}
    (H : LevFam.Split ι ΛP ΛK Λ0) (φ : DecoSet X.E n ST SG → C.V) :
    φ ∈ (formGSD C ΛP).EqFun ↔ φ ∈ (formGSD C ΛK).EqFun ∧
      ∀ a : ↥Λ0.grp, trF X n ST SG C.V (ι a.1) φ = (((Λ0.chr a)⁻¹ : X.Kˣ) : X.K) • φ := by
  rw [mem_formGSD_EqFun, mem_formGSD_EqFun]
  constructor
  · intro hφ
    refine ⟨fun γ k d => ?_, fun a => ?_⟩
    · obtain ⟨hm, e⟩ := H.sub k
      rw [← e]
      exact hφ γ ⟨k.1, hm⟩ d
    · funext d
      obtain ⟨hm, e⟩ := H.emb a⁻¹
      have h1 := hφ 1 ⟨_, hm⟩ d
      rw [e, map_one, map_inv] at h1
      rw [trF_apply, Pi.smul_apply, ← map_inv]
      exact h1
  · rintro ⟨h1, h2⟩ γ h d
    obtain ⟨a, k, e1, e2⟩ := H.fac h
    have h3 := congrFun (h2 a⁻¹) ((γ, (k.1 : GLG X.E n SG)) • d)
    rw [trF_apply, Pi.smul_apply, h1 γ k d, smul_smul, Prod.mk_mul_mk, one_mul, map_inv, inv_inv] at h3
    have e3 : (ι ((a⁻¹ : ↥Λ0.grp) : GLG X.E r SG0))⁻¹ = ι a.1 := by
      rw [Subgroup.coe_inv, map_inv, inv_inv]
    rw [e3] at h3
    rw [e1, h3, e2, smul_smul, Units.val_mul]
end Formalism.L2.Col
