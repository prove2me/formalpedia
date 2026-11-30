-- Prove2me | solution 1 for UpperTheory.V.Pa.BC.ring_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:58:16.330969+00:00
-- url     : https://prove2.me/submissions/980ee395-f03d-45f4-91db-38c1c6693ed1

import Definitions.hex_93.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_SinfRel
import Definitions.hex_6c.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_TilCo
import Definitions.hex_21.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_ResidBc
import Definitions.hex_60.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_PairBc
import Definitions.hex_0c.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_FreeBc
import Definitions.hex_42.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_RingBc
import Theorems.hex_9e.hex_93.Thm_P2M_UpperTheory_V_Pa_Til___algebraMap_e00e5043f6ef
import Theorems.hex_de.hex_af.Thm_P2M_UpperTheory_V_Pa_Til_map___259b07877a85
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_99.hex_d8.Thm_UpperTheory_V_Pa_BC_free_bc
import Theorems.hex_11.hex_72.Thm_UpperTheory_V_Pa_BC_pair_bc
import Theorems.hex_a3.hex_f0.Thm_UpperTheory_V_Pa_BC_resid_bc
import Theorems.hex_7f.hex_41.Thm_UpperTheory_V_Pa_BC_til_co
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct
private theorem lamEmb_X (O O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] (D : ℕ) (k : Fin D) :
    lamEmb O O' D (MvPowerSeries.X (.inr k)) = MvPowerSeries.X (.inr k) := by
  simp [lamEmb]
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct
namespace UpperTheory.V.Pa.BC
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (O O' : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[l] O] [CommRing O'] [IsLocalRing O'] [Algebra ℤ_[l] O'] [Algebra O O'] [IsScalarTower ℤ_[l] O O'] [IsLocalHom (algebraMap O O')] [Module.Finite O O'] [Module.Free O O'] (r : Resid G0.frame O n) (r' : Resid G0.frame O' n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] [IsCO O' (Til O O' B)] (u : Pair r B) (u' : Pair r' (Til O O' B)) (J : Ideal B) (D : ℕ) (b : TWBase u J Empty D) (b' : TWBase u' (J.map (Til.ι O O' B)) Unit D) (τ : Til O O' (abelian₂ O Empty D) ≃ₐ[O'] abelian₂ O' Unit D) (G : Glob l L) (h : G.Hom G0) (q : ℕ) (ut : Fin q → Fin n → O) (N : ℕ) (τS : Til O O' (Sinf O Empty D q n) ≃ₐ[O'] Sinf O' Unit D q n) (A : TWRing b h ut N), RBC r r' → u.Maps (Til.ι O O' B) u'.D u'.ψ → Nonempty (BaseRel b b' τ) → SinfRel l τ τS → ∃ A' : TWRing b' h (fun j i => algebraMap O O' (ut j i)) N, Nonempty (RingRel A A' τS) := by
  intro l _ L G0 n O O' _ _ _ _ _ _ _ _ _ _ _ _ _ r r' B _ _ _ _ u u' J D b b' τ G h q ut N τS A hr _ ⟨hb⟩ hS
  obtain ⟨rN', hN⟩ := (resid_bc l G.frame O O' n A.rN).1
  obtain ⟨hco, hloc, -⟩ := til_co O O' A.R
  obtain ⟨-, p', hp⟩ := pair_bc l G.frame O O' n A.rN rN' hN A.R (Til O O' A.R) (Til.ι O O' A.R)
    (Til.ι_algebraMap O O' A.R) A.p
  obtain ⟨e', he'⟩ := free_bc O O' (Sinf O Empty D q n) A.R A.s A.M _ A.rk A.e A.e_smul
    (Sinf O' Unit D q n) τS.toRingEquiv _ (hS.del A.a)
  have hc : Glob.Compat h rN' r' := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [hN.1, hr.1, A.compat.1]
      rfl
    · funext v i
      rw [hN.2.1, hr.2.1, A.compat.2.1]
    · funext v i
      rw [hN.2.2, hr.2.2, A.compat.2.2]
      rfl
  refine ⟨{ rN := rN', compat := hc, R := Til O O' A.R, p := p'
            s := (Til.map O' A.s).comp τS.symm.toAlgHom
            s_w := fun k => ?_
            U := fun j i => Til.ι O O' A.R (A.U j i)
            U_res := fun j i => ?_
            M := Til O O' A.R ⊗[A.R] A.M
            a := A.a, le_a := A.le_a, rk := A.rk, e := e'
            e_smul := fun z m => ?_ },
    ⟨{ ρ := AlgEquiv.refl, maps := hp, s := fun z => ?_, U := fun _ _ => rfl, ν := AddEquiv.refl _
       ν_smul := fun _ _ => rfl }⟩⟩
  · rw [← lamEmb_X O O' D k, ← hS.C, hb.wt, ← hp.2]
    change Til.map O' A.s (τS.symm (τS _)) = _
    rw [AlgEquiv.symm_apply_apply, Til.map_ι, A.s_w, map_sub, map_mul, map_one, Til.ι_algebraMap]
    rfl
  · rw [← Til.ι_algebraMap, ← map_sub]
    exact fun hu => A.U_res j i (IsLocalHom.map_nonunit _ hu)
  · have := he' (τS.symm z) m
    rw [show τS.toRingEquiv (τS.symm z) = z from τS.apply_symm_apply z] at this
    exact this
  · change Til.map O' A.s (τS.symm (τS z)) = Til.map O' A.s z
    rw [AlgEquiv.symm_apply_apply]
end UpperTheory.V.Pa.BC
