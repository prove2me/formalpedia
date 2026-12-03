-- Prove2me | solution 1 for Formalism.L2.Col.IsHeckeNbr.eq_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:00:59.607589+00:00
-- url     : https://prove2.me/submissions/fe171540-c78b-404d-85f3-c8c89e5f8538

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace IsHeckeNbr
theorem _root_.solution {N N' : Submodule (𝓞 E) (Sp E n)} (hlat : Submodule.IsLattice E N)
    (huni : IsUnimodular (hStd E n) N) (huni' : IsUnimodular (hStd E n) N')
    (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) {i : ℕ} (h : IsHeckeNbr P.asIdeal i N N') :
    N' = (N' ⊓ N) ⊔ (conjPrime₂ P).asIdeal • dual (hStd E n) (N' ⊓ N) := by
  obtain ⟨h1, h2, _⟩ := h
  rw [conjIdeal_asIdeal] at h2
  have hIJ : ∀ p ∈ (conjPrime₂ P).asIdeal, cO E p ∈ P.asIdeal := fun p hp => hp
  have hJI : ∀ p ∈ P.asIdeal, cO E p ∈ (conjPrime₂ P).asIdeal := fun p hp => by
    rw [mem_conjP, cO_cO]
    exact hp
  have hIN : (conjPrime₂ P).asIdeal • N ≤ N' ⊓ N := le_inf h2 Submodule.smul_le_right
  have hIN' : P.asIdeal • N' ≤ N' ⊓ N := le_inf Submodule.smul_le_right h1
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (conjPrime₂ P).ne_bot
  have hBl : Submodule.IsLattice E (N' ⊓ N) :=
    lattice_of_smul hlat hlat inf_le_right hp0 fun x hx => hIN (Submodule.smul_mem_smul hp hx)
  obtain ⟨_, hu⟩ := glue_unimodular hIJ hJI (exists_coprime hne) huni hBl inf_le_right hIN
  have hle : (N' ⊓ N) ⊔ (conjPrime₂ P).asIdeal • dual (hStd E n) (N' ⊓ N) ≤ N' := by
    refine sup_le inf_le_left (Submodule.smul_le.2 fun r hr u hu' => ?_)
    exact conj_smul_dual_mem huni' hIN' (hIJ r hr) hu'
  refine le_antisymm ?_ hle
  have h3 := dual_anti hle
  rwa [show dual (hStd E n) N' = N' from huni', show dual (hStd E n) _ = _ from hu] at h3
end IsHeckeNbr
end Formalism.L2.Col
