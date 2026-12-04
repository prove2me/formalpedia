-- Prove2me | Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
-- name    : GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:28:55.24672+00:00
-- url     : https://prove2.me/theorems/288e1e02-b397-5803-8389-2a7bae998c70
-- title:
--   Dirichlet Hecke Local
-- statement:
--   Definitions and structural lemmas for Dirichlet Hecke Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Theorems.hex_6b.hex_66.Thm_GroundTheory_Global_Cyclotomic_toZModPow_toPadicInt
import Theorems.hex_c6.hex_86.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_apply
import Theorems.hex_04.hex_d1.Thm_GroundTheory_Global_HeckeCharacter_not_dvd_conductor_iff
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_17.hex_b3.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding_of_ne
import Theorems.hex_76.hex_44.Thm_GroundTheory_Global_IdeleGroup_mem_standardOpenSubgroup
import Theorems.hex_d8.hex_68.Thm_GroundTheory_Global_IdeleGroup_not_dvd_conductor_iff
import Theorems.hex_ff.hex_59.Thm_GroundTheory_Global_RationalSymbol_padicRingEquiv_finiteProj
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Global_RationalSymbol_prime_placeOf
import Theorems.hex_9a.hex_c3.Thm_GroundTheory_Global_RationalSymbol_toPadicInt_unitPart_mk
import Theorems.hex_1c.hex_5a.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_castHom_proj
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
theorem proj_eq_of_forall {N : ℕ} [NeZero N] {z : ℤ̂} {a : ZMod N}
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), prime v ∣ N →
      PadicInt.toZModPow (N.factorization (prime v)) (toPadicInt (prime v) z) =
        ZMod.castHom (Nat.ordProj_dvd N (prime v)) _ a) :
    ProfiniteInteger.proj (modulus N) z = a := by
  refine eq_of_castHom_ordProj_eq (NeZero.ne N) fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv : prime (placeOf ⟨p, hpp⟩) = p := prime_placeOf ⟨p, hpp⟩
  have hdvd : prime (placeOf ⟨p, hpp⟩) ∣ N := by
    rw [hv]
    exact Nat.dvd_of_mem_primeFactors hp
  have h' := h (placeOf ⟨p, hpp⟩) hdvd
  clear hdvd
  generalize placeOf ⟨p, hpp⟩ = v at hv h'
  subst hv
  rw [toZModPow_toPadicInt] at h'
  rw [← h']
  exact ProfiniteInteger.castHom_proj (m := primePowPNat (prime v) (N.factorization (prime v)))
    (n := modulus N) (Nat.ordProj_dvd N (prime v)) z
theorem mem_adicCompletionIntegers_of_norm_le (v : HeightOneSpectrum (𝓞 ℚ)) {x : v.adicCompletion ℚ}
    (hx : ‖padicRingEquiv v x‖ ≤ 1) : x ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨y, hy, hyx⟩ := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).surjOn
    ((PadicInt.mem_subring_iff _).2 hx)
  have : y = x := (padicRingEquiv v).injective hyx
  exact this ▸ hy
theorem mem_positiveSubgroup_of {x : IdeleGroup ℚ}
    (hfin : ∀ w : HeightOneSpectrum (𝓞 ℚ), ‖padicRingEquiv w (finiteProj w x : w.adicCompletion ℚ)‖ = 1)
    (hre : 0 < (RationalIdeles.realPart x : ℝ)) : x ∈ RationalIdeles.positiveSubgroup := by
  refine RationalIdeles.mem_positiveSubgroup.2 ⟨(mem_standardOpenSubgroup ℚ).2 fun w ↦ ⟨?_, ?_⟩, hre⟩
  · rw [← coe_finiteProj]
    exact mem_adicCompletionIntegers_of_norm_le w (hfin w).le
  · rw [← coe_finiteProj, map_inv, Units.val_inv_eq_inv_val]
    refine mem_adicCompletionIntegers_of_norm_le w ?_
    rw [map_inv₀, norm_inv, hfin w, inv_one]
theorem realPart_finiteEmbedding (v : HeightOneSpectrum (𝓞 ℚ)) (a : (v.adicCompletion ℚ)ˣ) :
    RationalIdeles.realPart (finiteEmbedding v a) = 1 := by
  change RationalIdeles.realUnitsEquiv.toMulEquiv.toMonoidHom (toInfinite ℚ (finiteEmbedding v a)) = 1
  rw [toInfinite_finiteEmbedding, map_one]
theorem coe_unitAt (y : RationalIdeles.positiveSubgroup) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (((unitAt y v : ℤ_[prime v]ˣ) : ℤ_[prime v]) : ℚ_[prime v]) =
      padicRingEquiv v (finiteProj v (y : IdeleGroup ℚ) : v.adicCompletion ℚ) := by
  rw [padicRingEquiv_finiteProj, pow_zero, mul_one]
theorem toPadicInt_unitPart_inv_mk (y : RationalIdeles.positiveSubgroup) (v : HeightOneSpectrum (𝓞 ℚ)) :
    toPadicInt (prime v) (((unitPart (IdeleClassGroup.mk ℚ (y : IdeleGroup ℚ)))⁻¹ : ℤ̂ˣ) : ℤ̂) =
      (((unitAt y v)⁻¹ : ℤ_[prime v]ˣ) : ℤ_[prime v]) := by
  have h' : Units.map (toPadicInt (prime v)).toMonoidHom
      (unitPart (IdeleClassGroup.mk ℚ (y : IdeleGroup ℚ))) = unitAt y v :=
    Units.ext (toPadicInt_unitPart_mk y v)
  rw [← h', Units.coe_map_inv]
  rfl
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem coe_heckeCharacter_mk_of_forall (y : RationalIdeles.positiveSubgroup) {a : ZMod N}
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), prime v ∣ N →
      PadicInt.toZModPow (N.factorization (prime v)) (((unitAt y v)⁻¹ : ℤ_[prime v]ˣ) : ℤ_[prime v]) =
        ZMod.castHom (Nat.ordProj_dvd N (prime v)) _ a) :
    (heckeCharacter χ (IdeleClassGroup.mk ℚ (y : IdeleGroup ℚ)) : ℂ) = χ a := by
  rw [coe_heckeCharacter_apply, proj_eq_of_forall fun v hv ↦ by
    rw [toPadicInt_unitPart_inv_mk]
    exact h v hv]
theorem norm_padicRingEquiv_eq_one {v : HeightOneSpectrum (𝓞 ℚ)} {a : (v.adicCompletion ℚ)ˣ}
    (ha : a ∈ (Submonoid.ofClass (v.adicCompletionIntegers ℚ)).units) :
    ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ = 1 := by
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 ha
  have n1 : ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ ≤ 1 :=
    (PadicInt.mem_subring_iff _).1 ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).mapsTo h1)
  have n2 : ‖padicRingEquiv v ((a⁻¹ : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ)‖ ≤ 1 :=
    (PadicInt.mem_subring_iff _).1 ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).mapsTo h2)
  rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at n2
  have hpos : 0 < ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ :=
    norm_pos_iff.2 ((map_ne_zero _).2 a.ne_zero)
  exact le_antisymm n1 ((inv_le_one₀ hpos).1 n2)
theorem finiteEmbedding_mem_positiveSubgroup {v : HeightOneSpectrum (𝓞 ℚ)} {a : (v.adicCompletion ℚ)ˣ}
    (ha : ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ = 1) :
    finiteEmbedding v a ∈ RationalIdeles.positiveSubgroup := by
  refine mem_positiveSubgroup_of (fun w ↦ ?_) (by rw [realPart_finiteEmbedding, Units.val_one]; exact one_pos)
  by_cases hw : w = v
  · subst hw
    rw [finiteProj_finiteEmbedding]
    exact ha
  · rw [finiteProj_finiteEmbedding_of_ne hw, Units.val_one, map_one, norm_one]
theorem unitAt_eq_one {y : RationalIdeles.positiveSubgroup} {w : HeightOneSpectrum (𝓞 ℚ)}
    (h : finiteProj w (y : IdeleGroup ℚ) = 1) : unitAt y w = 1 :=
  Units.ext (Subtype.ext (by rw [coe_unitAt, h, Units.val_one, map_one, Units.val_one, PadicInt.coe_one]))
theorem heckeCharacter_finiteEmbedding_of_not_dvd {v : HeightOneSpectrum (𝓞 ℚ)} (hv : ¬ prime v ∣ N)
    {a : (v.adicCompletion ℚ)ˣ} (ha : ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ = 1) :
    heckeCharacter χ (IdeleClassGroup.mk ℚ (finiteEmbedding v a)) = 1 := by
  refine Circle.ext ?_
  rw [Circle.coe_one, ← map_one χ]
  refine coe_heckeCharacter_mk_of_forall χ ⟨_, finiteEmbedding_mem_positiveSubgroup ha⟩ fun w hw ↦ ?_
  have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
  rw [unitAt_eq_one (finiteProj_finiteEmbedding_of_ne hwv a), inv_one, Units.val_one, map_one, map_one]
theorem not_dvd_conductor_of_not_dvd {v : HeightOneSpectrum (𝓞 ℚ)} (hv : ¬ prime v ∣ N) :
    ¬ v.asIdeal ∣ (heckeCharacter χ).conductor :=
  ((heckeCharacter χ).not_dvd_conductor_iff v).2 fun _ ha ↦
    heckeCharacter_finiteEmbedding_of_not_dvd χ hv (norm_padicRingEquiv_eq_one ha)
def uniformizer (v : HeightOneSpectrum (𝓞 ℚ)) : (v.adicCompletion ℚ)ˣ :=
  finiteProj v (diagonal ℚ (primeRat v))
end DirichletHecke
end
end GroundTheory.Global


