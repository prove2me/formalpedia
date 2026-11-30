-- Prove2me | solution 1 for VariableBound.Fld.isFamily_list
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T00:23:08.157839+00:00
-- url     : https://prove2.me/submissions/a8721a94-12a9-4741-b993-039ee6a92e7c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d0.hex_83.Def_VariableBound_Field_Defs
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Definitions.hex_b6.hex_31.Def_VariableBound_Field_Transfer
import Theorems.hex_f9.hex_d3.Thm_VariableBound_Fld_isFamily_comap
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit



set_option autoImplicit false
section
section
open VariableBound VariableBound.Fld
open Groundwork Finset
namespace VariableBound.Fld
theorem _root_.solution {m v : ℕ} {ι U : Type} (Ω : Finset ι) (Γ : ι → Finset (Fin m)) (L : List U) (D : U → ι) (G : U → List ℕ)
    (hL : L.Nodup) (hD : ∀ u ∈ L, ∀ u' ∈ L, D u = D u' → u = u') (hΩ : ∀ w, w ∈ Ω ↔ ∃ u ∈ L, D u = w)
    (hG : ∀ u ∈ L, setD m (G u) = Γ (D u)) (h : AppVariables.IsFamily v Ω Γ) :
    #Ω = (L.map G).length ∧ AppVariables.IsFamily v (univ : Finset (Fin (L.map G).length)) fun i => setD m ((L.map G).get i) := by
  have hlen : (L.map G).length = L.length := List.length_map G
  let φ : Fin (L.map G).length ↪ ι := ⟨fun i => D (L.get (i.cast hlen)), fun i j hij => by
    have := hD _ (List.get_mem L _) _ (List.get_mem L _) hij
    have := (List.Nodup.get_inj_iff hL).1 this
    exact Fin.cast_injective hlen this⟩
  have hmap : Ω = (univ : Finset (Fin (L.map G).length)).map φ := by
    ext w
    rw [hΩ, Finset.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hu
      exact ⟨i.cast hlen.symm, Finset.mem_univ _, rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨_, List.get_mem L _, rfl⟩
  refine ⟨by rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin], ?_⟩
  have key := isFamily_comap h φ univ hmap
  have e : (fun i : Fin (L.map G).length => setD m ((L.map G).get i)) = fun i => Γ (φ i) := by
    funext i
    have : (L.map G).get i = G (L.get (i.cast hlen)) := by simp
    rw [this, hG _ (List.get_mem L _)]
    rfl
  rw [e]
  exact key
end VariableBound.Fld
