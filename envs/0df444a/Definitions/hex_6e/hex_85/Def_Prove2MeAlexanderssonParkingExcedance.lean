-- Prove2me | Definitions.hex_6e.hex_85.Def_Prove2MeAlexanderssonParkingExcedance
-- name    : Prove2MeAlexanderssonParkingExcedance
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:57:06.000181+00:00
-- url     : https://prove2.me/theorems/6e85e17d-e473-5a14-8cf7-a0898a32558e
-- title:
--   A nonreal root of the length-17 parking-function excedance polynomial — definitions
-- statement:
--   The indices and letters are zero based. A word is a parking word when at least i+1 of its entries are at most i for every i. Each strict excedance contributes one to the monomial exponent.
-- source:
--   Per Alexandersson’s real-rooted open-problem list, parking-function excedances, https://www.symmetricfunctions.com/realRootedOpenProblems.htm

import Mathlib

namespace Prove2MeAlexanderssonParkingExcedance

def Parking {n : ℕ} (a : Fin n → Fin n) : Prop := by
  classical
  exact ∀ i : Fin n, i.val+1 ≤ (Finset.univ.filter (fun j => a j ≤ i)).card

def excedances {n : ℕ} (a : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter (fun i => i < a i)).card

noncomputable def excedancePolynomial (n : ℕ) : Polynomial ℂ := by
  classical
  exact ∑ a : Fin n → Fin n, if Parking a then Polynomial.X^(excedances a) else 0

end Prove2MeAlexanderssonParkingExcedance


