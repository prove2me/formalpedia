-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.loc_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:32:45.960543+00:00
-- url     : https://prove2.me/submissions/8d8fea42-655e-49a0-8ded-1cf81fa14b9c

import Definitions.hex_7e.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrCore
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Theorems.hex_8a.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_loc_fwd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
theorem _root_.solution {Λ : Submodule (𝓞 E) (n → E)} (k : GL n 𝒜)
    (hk : ∀ u : n → 𝒜, u ∈ hat F Λ ↔ (k : Matrix n n 𝒜) *ᵥ u ∈ hat F Λ) (x : n → E ⊗[F] v.adicCompletion F) :
    x ∈ lv v Λ ↔ ((bc (prV (E := E) v) k : GL n (E ⊗[F] v.adicCompletion F)) : Matrix n n _) *ᵥ x ∈ lv v Λ := by
  constructor
  · exact loc_fwd v k (fun u hu => (hk u).1 hu) x
  · intro hx
    have hk' : ∀ u ∈ hat F Λ, ((k⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *ᵥ u ∈ hat F Λ := by
      intro u hu
      refine (hk _).2 ?_
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
      exact hu
    have h := loc_fwd v k⁻¹ hk' _ hx
    rwa [map_inv, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at h
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
