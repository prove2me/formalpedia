-- Prove2me | solution 1 for PositivityTheory.Xgn.lattice_height_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:48:14.819247+00:00
-- url     : https://prove2.me/submissions/f939053c-cf40-4925-a9ff-92c815408a88

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_1b.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateEigenLatticeEq
import Definitions.hex_81.hex_4a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_NatAbsDiscrMemDifferent
import Theorems.hex_d0.hex_6e.Thm_PositivityTheory_Xgn_LatticeHeightUnit_normalCpt_of_isCptGen
import Theorems.hex_d9.hex_62.Thm_PositivityTheory_Xgn_LatticeHeightUnit_pow_descend
import Theorems.hex_c6.hex_5c.Thm_PositivityTheory_Xgn_LatticeHeightUnit_isVBOn_of_isVB
import Theorems.hex_22.hex_d7.Thm_PositivityTheory_Xgn_LatticeHeightUnit_integers_regular
import Theorems.hex_d1.hex_cb.Thm_PositivityTheory_Xgn_LatticeHeightUnit_unitAt_natAbs_discr
import Theorems.hex_20.hex_ab.Thm_PositivityTheory_Xgn_LatticeHeightUnit_natAbs_discr_mem_different
import Theorems.hex_5c.hex_24.Thm_PositivityTheory_Xgn_LatticeHeightUnit_htOm_eq_omLat
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_b8.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_htDual_htW_eq_eigLat_of_htOm_eq_omLat
import Theorems.hex_56.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_lieLat_isVB_of_smooth
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory.Xgn.LatticeHeightUnit
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime], p ∈ S → Nonempty (GenTors 𝔐 p) → ¬ (p : ℤ) ∣ NumberField.discr E → ∀ (t : CMType H ⊕ CMType H) (q : Cpt 𝔐.ξ), (∀ r : ℕ, r.Prime → ¬ InFibre 𝔐.ξ r q) → 𝔐.HT p t q = 𝔐.dR t q := by
  intro E _ _ _ H D l Xo c O₀ _ β Y S Ω _ K _ J _ y 𝔐 p _ hpS hgt hpd t q hq
  obtain ⟨gt⟩ := hgt
  have hp : p.Prime := Fact.out
  have hgen : IsCptGen 𝔐.ξ := 𝔐.tie.gen
  obtain ⟨_, hsm, -, -, -, -⟩ := 𝔐.t.semi
  have hvb : 𝔐.M.lat.IsVBOn {q} (Module.finrank Ω 𝔐.Li) ⊤ :=
    isVBOn_of_isVB (lieLat_isVB_of_smooth 𝔐.X Ω 𝔐.ξ 𝔐.t.G 𝔐.Li 𝔐.M hgen hsm).1 {q}
  have hunit : ∀ r : ℕ, r.Prime → unitAt 𝔐.ξ q (r : Ω) := fun r hr => not_not.1 (hq r hr)
  have hchar : CharZero Ω := by
    rcases CharP.char_is_prime_or_zero Ω (ringChar Ω) with h | h
    · exact absurd ringChar.Nat.cast_ringChar (hunit _ h).1
    · have := ringChar.of_eq h
      exact CharP.charP_to_charZero Ω
  have hun : unitAt 𝔐.ξ q ((p ^ 𝔐.R p : ℕ) : Ω) := by
    obtain ⟨a1, a2, a3⟩ := hunit p hp
    refine ⟨?_, ?_, ?_⟩
    · push_cast
      exact pow_ne_zero _ a1
    · push_cast
      exact Subring.pow_mem _ a2 _
    · push_cast
      rw [← inv_pow]
      exact Subring.pow_mem _ a3 _
  have h1 : ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k) (xk g : Over.mk (spMap i ≫ 𝔐.ξ) ⟶ 𝔐.t.G)
      (c : kˣ), xk.left = spMap i ≫ (1 : Over.mk 𝔐.ξ ⟶ 𝔐.t.G).left → g ^ (p ^ 𝔐.R p) = 1 →
        Out.WeilIs 𝔐.t.G 𝔐.t.PP.L ((p ^ 𝔐.R p : ℕ) : ℤ) xk g (unitOn c) → (c : k) = 1 := by
    intro k _ _ i xk g c hxk hgn hW
    obtain ⟨x, hx⟩ := 𝔐.tors p hpS k i g hgn
    have hxn : x ^ (p ^ 𝔐.R p) = 1 := pow_descend i hx hgn
    obtain ⟨τ, hτ⟩ := (gt.t₂.onto x).1 hxn
    obtain ⟨x', hx'⟩ : ∃ x' : Fin (D.p + D.q) → 𝓞 E, qmk (p ^ 𝔐.R p) x' = τ := by
      refine ⟨fun j => (Ideal.Quotient.mk_surjective (Multiplicative.toAdd τ j)).choose, ?_⟩
      rw [← ofAdd_toAdd τ]
      unfold qmk
      congr 1
      funext j
      exact (Ideal.Quotient.mk_surjective (Multiplicative.toAdd τ j)).choose_spec
    have h0 : gt.t₂.pt (qmk (p ^ 𝔐.R p) (0 : Fin (D.p + D.q) → 𝓞 E)) = 1 := by
      have : qmk (p ^ 𝔐.R p) (0 : Fin (D.p + D.q) → 𝓞 E) = 1 := by
        unfold qmk
        simp
        rfl
      rw [this, map_one]
    have hx0 : xk.left = spMap i ≫ (gt.t₂.pt (qmk (p ^ 𝔐.R p) 0)).left := by
      rw [h0]
      exact hxk
    have hg1 : g.left = spMap i ≫ (gt.t₂.pt (qmk (p ^ 𝔐.R p) x')).left := by
      rw [hx', hτ]
      exact hx
    have hW' : Out.WeilIs 𝔐.t.G 𝔐.t.PP.L ((p : ℤ) ^ 𝔐.R p) xk g (unitOn c) := by
      rw [← Nat.cast_pow]
      exact hW
    have hw := (gt.weil 0 x' k i xk g c hx0 hg1).1 hW'
    rw [map_zero, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero, map_one] at hw
    exact hw
  have hom : 𝔐.M.htOm 𝔐.t.PP.L (p ^ 𝔐.R p) q = 𝔐.M.omLat q :=
    htOm_eq_omLat 𝔐.M 𝔐.t.PP.L (p ^ 𝔐.R p) q hun h1
  rcases t with τ | τ
  · have key := LieModel.htDual_htW_eq_eigLat_of_htOm_eq_omLat 𝔐.X Ω 𝔐.ξ 𝔐.t.G 𝔐.Li 𝔐.M 𝔐.t.PP.L
      (p ^ 𝔐.R p) (Module.finrank Ω 𝔐.Li) (𝓞 E) 𝔐.ρ (𝔐.emb (Sum.inl τ)) q hvb hom
    show 𝔐.M.htW 𝔐.t.PP.L (p ^ 𝔐.R p) 𝔐.ρ (𝔐.emb (Sum.inl τ)) (differentIdeal ℤ (𝓞 E)) q =
      𝔐.M.eigLat 𝔐.ρ (𝔐.emb (Sum.inl τ)) q
    apply key.2
    · intro a
      exact integers_regular (normalCpt_of_isCptGen hgen 𝔐.normal) (𝔐.emb (Sum.inl τ)) q a
    · refine ⟨((discr E).natAbs : 𝓞 E), natAbs_discr_mem_different E, ?_⟩
      rw [map_natCast]
      exact unitAt_natAbs_discr (fun r hr _ => hunit r hr)
  · have key := LieModel.htDual_htW_eq_eigLat_of_htOm_eq_omLat 𝔐.X Ω 𝔐.ξ 𝔐.t.G 𝔐.Li 𝔐.M 𝔐.t.PP.L
      (p ^ 𝔐.R p) (Module.finrank Ω 𝔐.Li) (𝓞 E) 𝔐.ρ (𝔐.emb (Sum.inr τ)) q hvb hom
    exact key.1
end PositivityTheory.Xgn
