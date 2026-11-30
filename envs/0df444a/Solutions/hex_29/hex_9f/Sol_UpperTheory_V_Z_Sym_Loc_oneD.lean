-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.oneD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:38:10.681979+00:00
-- url     : https://prove2.me/submissions/a3fc908a-ce52-43e1-8077-666be2512d1e

import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Definitions.hex_39.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsUnitOneAddGenerator
import Definitions.hex_82.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_MemRangeIff
import Definitions.hex_c4.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_OrbitImp
import Definitions.hex_93.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_OneD
import Theorems.hex_7b.hex_d9.Thm_UpperTheory_V_Z_Sym_Loc_dIso
import Theorems.hex_64.hex_1e.Thm_UpperTheory_V_Z_Sym_Loc_exists_a
import Theorems.hex_b0.hex_41.Thm_UpperTheory_V_Z_Sym_Loc_mem_ZK
import Theorems.hex_3c.hex_85.Thm_UpperTheory_V_Z_Sym_Loc_oneG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution : UpperTheory.V.Z.Sym.Loc.OneD := by
  intro O K _ _ _ _ _ Δ τ L hτ γ j h1 h2 hγ hD
  obtain ⟨φ, p1, p2, p3, p4⟩ := dIso O K Δ L
  obtain ⟨j', q1, q2, q3⟩ := p4 τ γ j h1 h2
  have sc : ∀ z : Kˣ, IsScal z (φ.symm (Matrix.GeneralLinearGroup.scalar (Fin 2) z)) := fun z => (p2 _ _).2 (by simp)
  have hZ : ∀ g, g ∈ ZD Δ ⊔ KD Δ O ↔ φ g ∈ ZK O K := fun g => by
    constructor
    · intro h
      refine (sup_le ?_ ?_ : ZD Δ ⊔ KD Δ O ≤ (ZK O K).comap φ.toMonoidHom) h
      · rintro s ⟨z, hz⟩
        exact Subgroup.mem_sup_left ⟨z, ((p2 z s).1 (congrArg Units.val hz).symm).symm⟩
      · exact fun k hk => Subgroup.mem_sup_right ((p1 k).2 hk)
    · intro h
      obtain ⟨z, k, e⟩ := mem_ZK.1 h
      rw [← φ.symm_apply_apply g, e, map_mul]
      exact mul_mem (Subgroup.mem_sup_left ⟨z, Units.ext (sc z).symm⟩) (Subgroup.mem_sup_right ((p1 _).1 (by rw [φ.apply_symm_apply]; exact ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := exists_a (K := K) (τ := τ)
  have ea : j a = γ := φ.injective (by rw [q3]; exact Units.ext (by rw [← q1, ← ha]; rfl))
  have back : ∀ y t x k, k ∈ ZK O K → φ y = jU j' t * x * k → ∃ u ∈ ZD Δ ⊔ KD Δ O, y = j t * φ.symm x * u := fun y t x k hk e =>
    ⟨φ.symm k, (hZ _).2 (by simpa using hk), φ.injective (by simp [e, q3])⟩
  obtain ⟨k₀, hk₀⟩ := (p1 γ).2 hγ
  obtain ⟨G1, G2⟩ := oneG O K Δ τ L j' q2 (fun s t => ⟨k₀ s t, by rw [q1, ← hk₀]; rfl⟩) hD
  have main : ∀ z : (Etau K τ)ˣ, ((z : Etau K τ) = ω ∨ (z : Etau K τ) = 1 + ω) → ∀ y, y⁻¹ * j z * y ∈ ZD Δ ⊔ KD Δ O →
      ∃ t, ∃ u ∈ ZD Δ ⊔ KD Δ O, y = j t * u := fun z hz y hy => by
    obtain ⟨t, k, hk, e⟩ := ((G2 z hz).2 (φ y)).1 (by simpa [q3] using (hZ _).1 hy)
    obtain ⟨u, hu, e'⟩ := back y t 1 k hk (by simpa using e)
    exact ⟨t, u, hu, by simpa using e'⟩
  refine ⟨?_, ea ▸ main a (.inl ha), fun z hz => ⟨(p1 _).1 (q3 z ▸ (G2 z (.inr hz)).1), main z (.inr hz)⟩⟩
  rw [← G1]
  ext t
  rw [Subgroup.mem_comap, Subgroup.mem_comap, hZ, q3]
end UpperTheory.V.Z.Sym.Loc
