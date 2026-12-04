-- Prove2me | solution 1 for GlobalTheory.Mem.R3.StdModel.ad_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:46:19.596491+00:00
-- url     : https://prove2.me/submissions/5e0822ac-f707-4161-80f6-9f6030a1cd59

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_e7.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsWtOfParUnique
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.StdModel
variable {X : Fields} {n : ℕ} (σ : X.K →+* ℂ)
variable [NeZero n]
variable {σ} {a : ℕ} {H Γ W : Type} [AddCommGroup W] [Module ℂ W]
  {mat : H → GL (Fin a) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)} {rat : Γ → GL (Fin a) X.E → Prop} {ρ : Γ → W → W}
  {ι : Type} {lam : X.Tau → DomWeight n} {rho : GL (Fin n) X.E →* Module.End X.K (VV X.K lam)}
namespace GlobalTheory.Mem.R3.StdModel
theorem _root_.solution {S : Finset (Pl X.E)} {Fm : ι → Type} {val : ∀ t, Fm t → DecoSet X.E n ∅ S → VV X.K lam}
    {ad : ∀ t, Fm t → H → W} (s : StdSide σ mat rat ρ lam rho (fun _ => S) Fm val ad) (t t' : ι) (φ : Fm t) (φ' : Fm t')
    (e : val t φ = val t' φ') : ad t φ = ad t' φ' := by
  obtain ⟨c, -, hr, -, hc, hx⟩ := s
  funext h
  obtain ⟨x, hm⟩ := hx h
  rw [hr hc t φ h x hm, hr hc t' φ' h x hm, e]
end GlobalTheory.Mem.R3.StdModel
