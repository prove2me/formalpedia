-- Prove2me | solution 1 for Formalism.L2.Col.exists_heckeNbr_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:50.811136+00:00
-- url     : https://prove2.me/submissions/7f2ad084-f000-4878-bd0a-238670c22b11

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_96.hex_ba.Thm_Formalism_L2_Col_glue_inf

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
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hlat : Submodule.IsLattice E N)
    (huni : IsUnimodular (hStd E n) N) (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) {i : ℕ}
    (φ : N →ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ (conjPrime₂ P).asIdeal)) (hφ : Function.Surjective φ) :
    ∃ N' : Submodule (𝓞 E) (Sp E n), Submodule.IsLattice E N' ∧ IsUnimodular (hStd E n) N' ∧
      IsHeckeNbr P.asIdeal i N N' ∧
      (∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → Q ≠ conjPrime₂ P → SameAt Q N N') ∧
      N' ⊓ N = (LinearMap.ker φ).map N.subtype := by
  have hIJ : ∀ p ∈ (conjPrime₂ P).asIdeal, cO E p ∈ P.asIdeal := fun p hp => hp
  have hJI : ∀ p ∈ P.asIdeal, cO E p ∈ (conjPrime₂ P).asIdeal := fun p hp => by
    rw [mem_conjP, cO_cO]
    exact hp
  have hcop := exists_coprime hne
  set B : Submodule (𝓞 E) (Sp E n) := (LinearMap.ker φ).map N.subtype with hB
  have hBN : B ≤ N := Submodule.map_subtype_le _ _
  have hIN : (conjPrime₂ P).asIdeal • N ≤ B := by
    rw [Submodule.smul_le]
    intro r hr x hx
    refine ⟨r • ⟨x, hx⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul]
    funext k
    rw [Pi.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul]
    rfl
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (conjPrime₂ P).ne_bot
  have hBl : Submodule.IsLattice E B :=
    lattice_of_smul hlat hlat hBN hp0 fun x hx => hIN (Submodule.smul_mem_smul hp hx)
  obtain ⟨hl', hu'⟩ := glue_unimodular hIJ hJI hcop huni hBl hBN hIN
  have h1 : P.asIdeal • (B ⊔ (conjPrime₂ P).asIdeal • dual (hStd E n) B) ≤ N := by
    rw [Submodule.smul_le]
    intro r hr y hy
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    rw [smul_add]
    exact N.add_mem (N.smul_mem r (hBN hb))
      (conj_smul_dual_mem huni hIN (hJI r hr) (Submodule.smul_le_right hz))
  have h2 : (conjPrime₂ P).asIdeal • N ≤ B ⊔ (conjPrime₂ P).asIdeal • dual (hStd E n) B := hIN.trans le_sup_left
  refine ⟨B ⊔ (conjPrime₂ P).asIdeal • dual (hStd E n) B, hl', hu', ?_, ?_, glue_inf hJI hcop huni hBN hIN⟩
  · unfold IsHeckeNbr
    rw [conjIdeal_asIdeal]
    refine ⟨h1, h2, ?_⟩
    have hk : ((B ⊔ (conjPrime₂ P).asIdeal • dual (hStd E n) B) ⊓ N).comap N.subtype = LinearMap.ker φ := by
      rw [glue_inf hJI hcop huni hBN hIN, hB,
        Submodule.comap_map_eq_of_injective N.injective_subtype]
    exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hφ)⟩
  · intro Q hQ hQ'
    obtain ⟨a, haP, haQ⟩ := exists_mem_notMem (Ne.symm hQ)
    obtain ⟨a', haP', haQ'⟩ := exists_mem_notMem (Ne.symm hQ')
    exact ⟨a, haQ, a', haQ', fun x hx => h1 (Submodule.smul_mem_smul haP hx),
      fun x hx => h2 (Submodule.smul_mem_smul haP' hx)⟩
end Formalism.L2.Col
