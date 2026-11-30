-- Prove2me | Definitions.hex_72.hex_aa.Def_CK_GeneralCK_Certificates_E8OriginSourceKExactSupport
-- name    : CK_GeneralCK_Certificates_E8OriginSourceKExactSupport
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T06:00:47.748863+00:00
-- url     : https://prove2.me/theorems/72aaa9ec-3812-40b6-a794-8f68e41f57d3
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8OriginSourceKExactSupport` (transplant)
-- statement:
--   Transplant of the Lean module `GeneralCK.Certificates.E8OriginSourceKExactSupport` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture). Every statement is the source's. One kind of proof is changed: the support-membership lemmas `pNData_mem_kSupport` (each product-data term's exponent pair lies in `kSupport`) are proved by one kernel evaluation (`decide +kernel` over the finite term list) instead of the source's case split with one `norm_num [kSupport]` per term, which exceeds the platform's time limit. Everything else is the original source, with project imports redirected to their transplanted bundles `Definitions.Def_CK_*`.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8OriginSourceKExactSupport` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8OriginSourceKExactSupport (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8OriginSourceKExactSupport.lean)

import Definitions.hex_ac.hex_db.Def_CK_GeneralCK_Certificates_E8OriginSourceKExactSupport_part01

namespace GeneralCK.Certificates.E8OriginSourceKExactReplay

open E8OriginPolynomialLower
open E8ExactBivariatePolynomial
open E8OriginSourceKProducts
open E8OriginSourceKCoefficientReplay

set_option maxRecDepth 100000

theorem p10Data_mem_kSupport (r : Term)
    (hr : r ∈ E8OriginSourceKProducts.p10Data) : (r.i, r.j) ∈ kSupport := by
  have h : ∀ r ∈ E8OriginSourceKProducts.p10Data, (r.i, r.j) ∈ kSupport := by decide +kernel
  exact h r hr

theorem p11Data_mem_kSupport (r : Term)
    (hr : r ∈ E8OriginSourceKProducts.p11Data) : (r.i, r.j) ∈ kSupport := by
  have h : ∀ r ∈ E8OriginSourceKProducts.p11Data, (r.i, r.j) ∈ kSupport := by decide +kernel
  exact h r hr

end GeneralCK.Certificates.E8OriginSourceKExactReplay


