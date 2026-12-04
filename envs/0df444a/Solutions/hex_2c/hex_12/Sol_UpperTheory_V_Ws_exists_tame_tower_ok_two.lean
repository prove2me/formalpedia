-- Prove2me | solution 1 for UpperTheory.V.Ws.exists_tame_tower_ok_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:33:59.666958+00:00
-- url     : https://prove2.me/submissions/06c17e01-c154-4592-9b9e-f0f6a92425ac

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_71.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_MkTower
import Definitions.hex_89.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_QuadEx
import Definitions.hex_65.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_FixAb
import Definitions.hex_4f.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_FixInf
import Definitions.hex_d4.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_KxKapL
import Definitions.hex_ef.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_PsiCc
import Definitions.hex_c0.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_NegVal
import Definitions.hex_ec.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsDecompositionElementAtLXiPowFourNeOne
import Definitions.hex_30.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsInertiaElementAtTwoXiPowFourNeOne
import Definitions.hex_40.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_Elts2
import Definitions.hex_30.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_CharacterSubgroupOpenEvenIndexTamePower
import Definitions.hex_a1.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_OddPowNe
import Definitions.hex_97.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_Ok2B
import Definitions.hex_e3.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_Two2
import Definitions.hex_d8.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_BigOm
import Definitions.hex_36.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ExistsTameTowerOkTwo
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c9.hex_ab.Thm_UpperTheory_V_Keep_loc2
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_33.hex_c6.Thm_UpperTheory_V_Ws_characterSubgroup_open_even_index_tame_power
import Theorems.hex_2a.hex_9c.Thm_UpperTheory_V_Ws_elts2
import Theorems.hex_7d.hex_5d.Thm_UpperTheory_V_Ws_ev2
import Theorems.hex_02.hex_05.Thm_UpperTheory_V_Ws_exists_decomposition_element_at_l_xi_pow_four_ne_one
import Theorems.hex_39.hex_af.Thm_UpperTheory_V_Ws_exists_inertia_element_at_two_xi_pow_four_ne_one
import Theorems.hex_a7.hex_cf.Thm_UpperTheory_V_Ws_exists_resQ
import Theorems.hex_4a.hex_53.Thm_UpperTheory_V_Ws_fixAb
import Theorems.hex_d9.hex_86.Thm_UpperTheory_V_Ws_fixInf
import Theorems.hex_72.hex_4a.Thm_UpperTheory_V_Ws_kapEx
import Theorems.hex_44.hex_1c.Thm_UpperTheory_V_Ws_mkTower
import Theorems.hex_20.hex_cf.Thm_UpperTheory_V_Ws_ok2A
import Theorems.hex_f0.hex_db.Thm_UpperTheory_V_Ws_ok2B
import Theorems.hex_e1.hex_8a.Thm_UpperTheory_V_Ws_quadEx
import Theorems.hex_92.hex_55.Thm_UpperTheory_V_Ws_two2
import Theorems.hex_7f.hex_88.Thm_UpperTheory_V_Ws_xi2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), Ctx2 D → ∀ pr, LabOk D pr → ∃ T : Tower D, T.pr = pr ∧ T.Ok ∧ T.Two ∧ TameL l T.F := by
  intro Ω _ _ _ l _ c D hC pr hpr
  have hD := hC.1
  obtain ⟨κ, hκ⟩ : ∃ κ, Kap D κ := by
    obtain ⟨-, h, t, e, ψ, -, -, -, -, -, hO⟩ := hC
    exact kapEx D hD h.N ψ hO.psi
  obtain ⟨j, hj⟩ := hκ.pow
  obtain ⟨p₃, φ, hφ⟩ := quadEx Ω 1 D.S hD.S_prime
  have h1 : ∀ q ∈ insert p₃ D.S, q.Prime := Finset.forall_mem_insert _ _ _ |>.2 ⟨hφ.prime, hD.S_prime⟩
  obtain ⟨p, η, hη⟩ := quadEx Ω (-1) _ h1
  obtain ⟨p', η', hη'⟩ := quadEx Ω (-1) (insert p (insert p₃ D.S)) (Finset.forall_mem_insert _ _ _ |>.2 ⟨hη.prime, h1⟩)
  obtain ⟨x1, x2, x3⟩ := xi2 D hC
  let X : Set2 D := ⟨κ, p₃, p, p', φ, η, η', hκ, hφ, hη, hη', x3, x1, x2, ev2 D hC κ j hj, exists_decomposition_element_at_l_xi_pow_four_ne_one D hC κ j hj, exists_inertia_element_at_two_xi_pow_four_ne_one D hC κ j hj⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := characterSubgroup_open_even_index_tame_power D hD X
  obtain ⟨F, _, _, hF, dF⟩ := fixAb Ω X.H b1 b2
  obtain ⟨K, _, _, hK, dK⟩ := fixAb Ω η.ker hη.opn (Abelianization.commutator_subset_ker η)
  obtain ⟨k₀, _, _, hk, dk⟩ := fixAb Ω φ.ker hφ.opn (Abelianization.commutator_subset_ker φ)
  rw [hη.idx] at dK
  rw [hφ.idx] at dk
  haveI : IsTotallyReal F := (fixInf Ω F).1 (hF ▸ b3)
  haveI : IsCMField K := (fixInf Ω K).2 (fun σ hσ h => by
    rw [hK, MonoidHom.mem_ker, hη.cc σ hσ] at h
    exact absurd h (by decide)) dK
  have rk : IsTotallyReal k₀ := (fixInf Ω k₀).1 fun σ hσ => hk ▸ hφ.cc σ hσ
  have sp : ∀ q ∈ D.S, ∀ A : ValuationSubring Ω, A.valuation (q : Ω) < 1 → Dec (F := ℚ) A ≤ K.fixingSubgroup :=
    fun q hq A hA => hK ▸ hη.split q (Finset.mem_insert_of_mem hq) A hA
  obtain ⟨a, u, t, hE⟩ := elts2 D hD X
  obtain ⟨g0, hg0⟩ := exists_resQ (F := F) (g := t) (hF ▸ hE.t_mem.1)
  obtain ⟨T, e1, e2, e3, e4⟩ := mkTower D hD pr K F dK (sp l hD.l_mem) g0
  have hT : X.On T := ⟨e3 ▸ hF, e2 ▸ hK⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := ok2A D hD X T hT a u t hE
  obtain ⟨c1, c2, c3, c4⟩ := ok2B D hD X T hT
  have ev : Even T.d := by
    rw [Tower.d, IntermediateField.finrank_eq_fixingSubgroup_index, hT.1]
    exact b4
  exact ⟨T, e1, ⟨e1 ▸ hpr, ev, c1, e2 ▸ sp, a1, a2, a3, a4, c2, c3, c4, a5 (e4.trans hg0), UpperTheory.V.Keep.loc2 D hC X T hT⟩,
    two2 D hD X T hT k₀ dk rk hk, fun A hA g hg => hT.1 ▸ b5 A hA g hg⟩
end UpperTheory.V.Ws
