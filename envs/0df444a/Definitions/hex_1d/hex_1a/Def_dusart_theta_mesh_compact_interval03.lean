-- Prove2me | Definitions.hex_1d.hex_1a.Def_dusart_theta_mesh_compact_interval03
-- name    : dusart_theta_mesh_compact_interval03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T02:58:19.285995+00:00
-- url     : https://prove2.me/theorems/1d1ade4b-1ec7-4c76-a47a-63b55fcec41c
-- title:
--   Certified theta upper interval from 3220562176 to 4831174912
-- statement:
--   Put $a=3220562176$, $b=4831174912$, $u=3220498643003530$, and $v=4831110639262732$. The Chebyshev theta function satisfies
--
--   $$10^6\theta(a)\le u\ \Longrightarrow\ \left(10^6\theta(b)\le v\quad\text{and}\quad\forall x\in[a,b),\ \theta(x)\le x+100000+x/10000\right).$$
--
--   This certifies one contiguous interval of the upper bound used in the finite fourth-power logarithmic theta estimate. The endpoint carry can be passed to the next interval.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Complete finite interval certificate.

import Definitions.hex_e4.hex_a6.Def_dusart_theta_mesh_compact_soundness
import Theorems.hex_15.hex_cc.Thm_dusart_theta_mesh_generic_group288
import Theorems.hex_eb.hex_88.Thm_dusart_theta_mesh_generic_group289
import Theorems.hex_12.hex_c7.Thm_dusart_theta_mesh_generic_group290
import Theorems.hex_cc.hex_b4.Thm_dusart_theta_mesh_generic_group291
import Theorems.hex_e9.hex_61.Thm_dusart_theta_mesh_generic_group292
import Theorems.hex_14.hex_f6.Thm_dusart_theta_mesh_generic_group293
import Theorems.hex_15.hex_5c.Thm_dusart_theta_mesh_generic_group294
import Theorems.hex_75.hex_8e.Thm_dusart_theta_mesh_generic_group295
import Theorems.hex_ac.hex_ea.Thm_dusart_theta_mesh_generic_group296
import Theorems.hex_89.hex_40.Thm_dusart_theta_mesh_generic_group297
import Theorems.hex_d4.hex_87.Thm_dusart_theta_mesh_generic_group298
import Theorems.hex_01.hex_12.Thm_dusart_theta_mesh_generic_group299
import Theorems.hex_de.hex_57.Thm_dusart_theta_mesh_generic_group300
import Theorems.hex_f8.hex_a9.Thm_dusart_theta_mesh_generic_group301
import Theorems.hex_20.hex_2f.Thm_dusart_theta_mesh_generic_group302
import Theorems.hex_0d.hex_47.Thm_dusart_theta_mesh_generic_group303
import Theorems.hex_f9.hex_f6.Thm_dusart_theta_mesh_generic_group304
import Theorems.hex_37.hex_f6.Thm_dusart_theta_mesh_generic_group305
import Theorems.hex_89.hex_be.Thm_dusart_theta_mesh_generic_group306
import Theorems.hex_a8.hex_5b.Thm_dusart_theta_mesh_generic_group307
import Theorems.hex_66.hex_fe.Thm_dusart_theta_mesh_generic_group308
import Theorems.hex_62.hex_db.Thm_dusart_theta_mesh_generic_group309
import Theorems.hex_73.hex_8b.Thm_dusart_theta_mesh_generic_group310
import Theorems.hex_38.hex_7e.Thm_dusart_theta_mesh_generic_group311
import Theorems.hex_34.hex_05.Thm_dusart_theta_mesh_generic_group312
import Theorems.hex_16.hex_c1.Thm_dusart_theta_mesh_generic_group313
import Theorems.hex_2f.hex_e6.Thm_dusart_theta_mesh_generic_group314
import Theorems.hex_4b.hex_05.Thm_dusart_theta_mesh_generic_group315
import Theorems.hex_68.hex_8f.Thm_dusart_theta_mesh_generic_group316
import Theorems.hex_e9.hex_5b.Thm_dusart_theta_mesh_generic_group317
import Theorems.hex_46.hex_61.Thm_dusart_theta_mesh_generic_group318
import Theorems.hex_ad.hex_fa.Thm_dusart_theta_mesh_generic_group319
import Theorems.hex_71.hex_7f.Thm_dusart_theta_mesh_generic_group320
import Theorems.hex_1b.hex_16.Thm_dusart_theta_mesh_generic_group321
import Theorems.hex_bf.hex_0e.Thm_dusart_theta_mesh_generic_group322
import Theorems.hex_43.hex_59.Thm_dusart_theta_mesh_generic_group323
import Theorems.hex_21.hex_8d.Thm_dusart_theta_mesh_generic_group324
import Theorems.hex_48.hex_0a.Thm_dusart_theta_mesh_generic_group325
import Theorems.hex_e1.hex_67.Thm_dusart_theta_mesh_generic_group326
import Theorems.hex_02.hex_6f.Thm_dusart_theta_mesh_generic_group327
import Theorems.hex_9c.hex_ae.Thm_dusart_theta_mesh_generic_group328
import Theorems.hex_9d.hex_e9.Thm_dusart_theta_mesh_generic_group329
import Theorems.hex_c1.hex_35.Thm_dusart_theta_mesh_generic_group330
import Theorems.hex_16.hex_d2.Thm_dusart_theta_mesh_generic_group331
import Theorems.hex_ce.hex_bc.Thm_dusart_theta_mesh_generic_group332
import Theorems.hex_7d.hex_a1.Thm_dusart_theta_mesh_generic_group333
import Theorems.hex_aa.hex_43.Thm_dusart_theta_mesh_generic_group334
import Theorems.hex_c2.hex_96.Thm_dusart_theta_mesh_generic_group335
import Theorems.hex_8b.hex_21.Thm_dusart_theta_mesh_generic_group336
import Theorems.hex_95.hex_18.Thm_dusart_theta_mesh_generic_group337
import Theorems.hex_c2.hex_d7.Thm_dusart_theta_mesh_generic_group338
import Theorems.hex_ba.hex_98.Thm_dusart_theta_mesh_generic_group339
import Theorems.hex_96.hex_71.Thm_dusart_theta_mesh_generic_group340
import Theorems.hex_61.hex_24.Thm_dusart_theta_mesh_generic_group341
import Theorems.hex_9f.hex_a6.Thm_dusart_theta_mesh_generic_group342
import Theorems.hex_99.hex_bf.Thm_dusart_theta_mesh_generic_group343
import Theorems.hex_3c.hex_1e.Thm_dusart_theta_mesh_generic_group344
import Theorems.hex_b0.hex_51.Thm_dusart_theta_mesh_generic_group345
import Theorems.hex_4c.hex_69.Thm_dusart_theta_mesh_generic_group346
import Theorems.hex_3b.hex_ab.Thm_dusart_theta_mesh_generic_group347
import Theorems.hex_93.hex_1b.Thm_dusart_theta_mesh_generic_group348
import Theorems.hex_7c.hex_9f.Thm_dusart_theta_mesh_generic_group349
import Theorems.hex_ba.hex_ec.Thm_dusart_theta_mesh_generic_group350
import Theorems.hex_f5.hex_50.Thm_dusart_theta_mesh_generic_group351
import Theorems.hex_91.hex_94.Thm_dusart_theta_mesh_generic_group352
import Theorems.hex_27.hex_e4.Thm_dusart_theta_mesh_generic_group353
import Theorems.hex_b4.hex_d2.Thm_dusart_theta_mesh_generic_group354
import Theorems.hex_ee.hex_a8.Thm_dusart_theta_mesh_generic_group355
import Theorems.hex_34.hex_9f.Thm_dusart_theta_mesh_generic_group356
import Theorems.hex_f8.hex_e1.Thm_dusart_theta_mesh_generic_group357
import Theorems.hex_c4.hex_98.Thm_dusart_theta_mesh_generic_group358
import Theorems.hex_5b.hex_0b.Thm_dusart_theta_mesh_generic_group359
import Theorems.hex_ad.hex_dc.Thm_dusart_theta_mesh_generic_group360
import Theorems.hex_f0.hex_fa.Thm_dusart_theta_mesh_generic_group361
import Theorems.hex_9e.hex_d9.Thm_dusart_theta_mesh_generic_group362
import Theorems.hex_ae.hex_4c.Thm_dusart_theta_mesh_generic_group363
import Theorems.hex_1e.hex_b3.Thm_dusart_theta_mesh_generic_group364
import Theorems.hex_a2.hex_b9.Thm_dusart_theta_mesh_generic_group365
import Theorems.hex_f5.hex_18.Thm_dusart_theta_mesh_generic_group366
import Theorems.hex_a5.hex_09.Thm_dusart_theta_mesh_generic_group367
import Theorems.hex_1f.hex_00.Thm_dusart_theta_mesh_generic_group368
import Theorems.hex_00.hex_ad.Thm_dusart_theta_mesh_generic_group369
import Theorems.hex_0b.hex_0e.Thm_dusart_theta_mesh_generic_group370
import Theorems.hex_bc.hex_cd.Thm_dusart_theta_mesh_generic_group371
import Theorems.hex_45.hex_94.Thm_dusart_theta_mesh_generic_group372
import Theorems.hex_f8.hex_09.Thm_dusart_theta_mesh_generic_group373
import Theorems.hex_72.hex_34.Thm_dusart_theta_mesh_generic_group374
import Theorems.hex_6c.hex_6a.Thm_dusart_theta_mesh_generic_group375
import Theorems.hex_04.hex_bc.Thm_dusart_theta_mesh_generic_group376
import Theorems.hex_1c.hex_f8.Thm_dusart_theta_mesh_generic_group377
import Theorems.hex_66.hex_4c.Thm_dusart_theta_mesh_generic_group378
import Theorems.hex_ce.hex_aa.Thm_dusart_theta_mesh_generic_group379
import Theorems.hex_25.hex_a3.Thm_dusart_theta_mesh_generic_group380
import Theorems.hex_37.hex_47.Thm_dusart_theta_mesh_generic_group381
import Theorems.hex_08.hex_7d.Thm_dusart_theta_mesh_generic_group382
import Theorems.hex_15.hex_4c.Thm_dusart_theta_mesh_generic_group383
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartCompactIntervals
theorem interval3_generic : DusartNumeric.GenericSpec 3220562176 4831174912 3220498643003530 4831110639262732 := by
 intro S step compose
 exact (compose (compose (compose (compose (compose (compose (dusart_theta_mesh_generic_group288 S step @compose) (compose (dusart_theta_mesh_generic_group289 S step @compose) (dusart_theta_mesh_generic_group290 S step @compose))) (compose (dusart_theta_mesh_generic_group291 S step @compose) (compose (dusart_theta_mesh_generic_group292 S step @compose) (dusart_theta_mesh_generic_group293 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group294 S step @compose) (compose (dusart_theta_mesh_generic_group295 S step @compose) (dusart_theta_mesh_generic_group296 S step @compose))) (compose (dusart_theta_mesh_generic_group297 S step @compose) (compose (dusart_theta_mesh_generic_group298 S step @compose) (dusart_theta_mesh_generic_group299 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group300 S step @compose) (compose (dusart_theta_mesh_generic_group301 S step @compose) (dusart_theta_mesh_generic_group302 S step @compose))) (compose (dusart_theta_mesh_generic_group303 S step @compose) (compose (dusart_theta_mesh_generic_group304 S step @compose) (dusart_theta_mesh_generic_group305 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group306 S step @compose) (compose (dusart_theta_mesh_generic_group307 S step @compose) (dusart_theta_mesh_generic_group308 S step @compose))) (compose (dusart_theta_mesh_generic_group309 S step @compose) (compose (dusart_theta_mesh_generic_group310 S step @compose) (dusart_theta_mesh_generic_group311 S step @compose)))))) (compose (compose (compose (compose (dusart_theta_mesh_generic_group312 S step @compose) (compose (dusart_theta_mesh_generic_group313 S step @compose) (dusart_theta_mesh_generic_group314 S step @compose))) (compose (dusart_theta_mesh_generic_group315 S step @compose) (compose (dusart_theta_mesh_generic_group316 S step @compose) (dusart_theta_mesh_generic_group317 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group318 S step @compose) (compose (dusart_theta_mesh_generic_group319 S step @compose) (dusart_theta_mesh_generic_group320 S step @compose))) (compose (dusart_theta_mesh_generic_group321 S step @compose) (compose (dusart_theta_mesh_generic_group322 S step @compose) (dusart_theta_mesh_generic_group323 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group324 S step @compose) (compose (dusart_theta_mesh_generic_group325 S step @compose) (dusart_theta_mesh_generic_group326 S step @compose))) (compose (dusart_theta_mesh_generic_group327 S step @compose) (compose (dusart_theta_mesh_generic_group328 S step @compose) (dusart_theta_mesh_generic_group329 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group330 S step @compose) (compose (dusart_theta_mesh_generic_group331 S step @compose) (dusart_theta_mesh_generic_group332 S step @compose))) (compose (dusart_theta_mesh_generic_group333 S step @compose) (compose (dusart_theta_mesh_generic_group334 S step @compose) (dusart_theta_mesh_generic_group335 S step @compose))))))) (compose (compose (compose (compose (compose (dusart_theta_mesh_generic_group336 S step @compose) (compose (dusart_theta_mesh_generic_group337 S step @compose) (dusart_theta_mesh_generic_group338 S step @compose))) (compose (dusart_theta_mesh_generic_group339 S step @compose) (compose (dusart_theta_mesh_generic_group340 S step @compose) (dusart_theta_mesh_generic_group341 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group342 S step @compose) (compose (dusart_theta_mesh_generic_group343 S step @compose) (dusart_theta_mesh_generic_group344 S step @compose))) (compose (dusart_theta_mesh_generic_group345 S step @compose) (compose (dusart_theta_mesh_generic_group346 S step @compose) (dusart_theta_mesh_generic_group347 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group348 S step @compose) (compose (dusart_theta_mesh_generic_group349 S step @compose) (dusart_theta_mesh_generic_group350 S step @compose))) (compose (dusart_theta_mesh_generic_group351 S step @compose) (compose (dusart_theta_mesh_generic_group352 S step @compose) (dusart_theta_mesh_generic_group353 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group354 S step @compose) (compose (dusart_theta_mesh_generic_group355 S step @compose) (dusart_theta_mesh_generic_group356 S step @compose))) (compose (dusart_theta_mesh_generic_group357 S step @compose) (compose (dusart_theta_mesh_generic_group358 S step @compose) (dusart_theta_mesh_generic_group359 S step @compose)))))) (compose (compose (compose (compose (dusart_theta_mesh_generic_group360 S step @compose) (compose (dusart_theta_mesh_generic_group361 S step @compose) (dusart_theta_mesh_generic_group362 S step @compose))) (compose (dusart_theta_mesh_generic_group363 S step @compose) (compose (dusart_theta_mesh_generic_group364 S step @compose) (dusart_theta_mesh_generic_group365 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group366 S step @compose) (compose (dusart_theta_mesh_generic_group367 S step @compose) (dusart_theta_mesh_generic_group368 S step @compose))) (compose (dusart_theta_mesh_generic_group369 S step @compose) (compose (dusart_theta_mesh_generic_group370 S step @compose) (dusart_theta_mesh_generic_group371 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group372 S step @compose) (compose (dusart_theta_mesh_generic_group373 S step @compose) (dusart_theta_mesh_generic_group374 S step @compose))) (compose (dusart_theta_mesh_generic_group375 S step @compose) (compose (dusart_theta_mesh_generic_group376 S step @compose) (dusart_theta_mesh_generic_group377 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group378 S step @compose) (compose (dusart_theta_mesh_generic_group379 S step @compose) (dusart_theta_mesh_generic_group380 S step @compose))) (compose (dusart_theta_mesh_generic_group381 S step @compose) (compose (dusart_theta_mesh_generic_group382 S step @compose) (dusart_theta_mesh_generic_group383 S step @compose))))))))
theorem interval3 : DusartMeshUpper.Literal.Spec 3220562176 4831174912 3220498643003530 4831110639262732 :=
 DusartProvedBridge.interpret interval3_generic
end DusartCompactIntervals


