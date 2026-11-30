-- Prove2me | Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:55:01.831677+00:00
-- url     : https://prove2.me/theorems/b2f1634e-5bb7-5f97-a5a6-aacee6de1742
-- title:
--   PNormal Model Place
-- statement:
--   Definitions and structural lemmas for PNormal Model Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)
theorem eval_rename_inl (f : MvPolynomial (Fin n) ℂ) :
    eval w (rename Sum.inl f) = eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) f := by
  rw [eval_rename]; rfl
theorem rename_mem_normalModel {f : MvPolynomial (Fin n) ℂ} (hf : f ∈ J) : rename Sum.inl f ∈ M.ideal := by
  rw [← M.comap_eq] at hf; exact hf
def toPointLocalization :
    Localization.AtPrime (RingHom.ker (eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) : MvPolynomial (Fin n) ℂ →+* ℂ)) →+*
      Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)) :=
  IsLocalization.map (T := (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)).primeCompl) _
    (rename Sum.inl : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin M.m) ℂ).toRingHom
    (fun s hs => by
      show rename Sum.inl s ∈ (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)).primeCompl
      rw [Ideal.mem_primeCompl_iff, RingHom.mem_ker, eval_rename_inl]
      exact fun h => (Ideal.mem_primeCompl_iff.1 hs) (RingHom.mem_ker.2 h))
def curveToPoint : curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) →+* pointLocalRing M.ideal w :=
  Ideal.quotientMap _ (toPointLocalization M w) (by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, Ideal.mem_comap, toPointLocalization, IsLocalization.map_eq]
    exact Ideal.mem_map_of_mem _ (rename_mem_normalModel M hf))
end NormalModelPlace
end
set_option hygiene false in
local notation "𝒜" => MvPolynomial (Fin n) ℂ
set_option hygiene false in
local notation "ℬ" => MvPolynomial (Fin n ⊕ Fin M.m) ℂ
set_option hygiene false in
local notation "𝒪" => curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)
set_option hygiene false in
local notation "𝒪̄" => curveNormalisation J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)
set_option hygiene false in
local notation "𝒯" => pointLocalRing M.ideal w
set_option hygiene false in
local notation "𝒦" => FractionRing (curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w))
set_option hygiene false in
local notation "ℱ" => FractionRing (pointLocalRing M.ideal w)
set_option hygiene false in
local notation "𝔏" => Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ))
noncomputable section
end
end GroundTheory.Heights₂.Heights


